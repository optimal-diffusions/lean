import DiffusionLower.Revision20261203.PreprocessingSinePosteriorProduct
import DiffusionLower.Revision20261203.PreprocessingRatioBasic

/-! The small-smoothing hard prior is an actual measure on the original
ambient Euclidean space. Its true smoothed density ratio has the exact
Gaussian-bridge formula appearing in the manuscript. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1500000
variable {r : ℕ}

def physicalSinePriorRatio (h : ℝ) (sg : Orthant r → Bool) (freq : Orthant r → ℝ)
    (y : Euc (r+1)) : ℝ :=
  orthantSineRatio h sg freq (physicalBlockSplit r 1 y).1 ((physicalBlockSplit r 1 y).2 0)

private theorem measurable_ambientSinePayload : Measurable (fun x : Euc 1 => x 0) := by
  fun_prop

private theorem measurable_ambientSineProject (r : ℕ) :
    Measurable (fun p : Euc r × Euc 1 => (p.1,p.2 0)) :=
  measurable_fst.prodMk (measurable_ambientSinePayload.comp measurable_snd)

theorem physicalSinePriorRatio_measurable (h : ℝ) (sg : Orthant r → Bool)
    (freq : Orthant r → ℝ) : Measurable (physicalSinePriorRatio h sg freq) := by
  let f : Euc r × ℝ → ℝ := fun p => orthantSineRatio h sg freq p.1 p.2
  let p : Euc r × Euc 1 → Euc r × ℝ := fun p => (p.1,p.2 0)
  have hf : Measurable f := orthantSineRatio_measurable h sg freq
  have hp : Measurable p := measurable_ambientSineProject r
  change Measurable ((f ∘ p) ∘ physicalBlockSplit r 1)
  exact (hf.comp hp).comp (physicalBlockSplit r 1).continuous.measurable

def physicalSinePrior (h : ℝ) (sg : Orthant r → Bool) (freq : Orthant r → ℝ) :
    Measure (Euc (r+1)) :=
  (stdGaussian (Euc (r+1))).withDensity
    (fun y => ENNReal.ofReal (physicalSinePriorRatio h sg freq y))

theorem physicalSinePrior_probability {h : ℝ} (hh : 0<h)
    (sg : Orthant r → Bool) (freq : Orthant r → ℝ) :
    IsProbabilityMeasure (physicalSinePrior h sg freq) := by
  let G := stdGaussian (Euc (r+1))
  let e := physicalBlockSplit r 1
  let proj : Euc 1 → ℝ := fun a => a 0
  let p : Euc r × Euc 1 → Euc r × ℝ := Prod.map id proj
  let f : Euc r × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (orthantSineRatio h sg freq z.1 z.2)
  have hp : Measurable p := measurable_id.prodMap (by unfold proj; fun_prop)
  have hf : Measurable f := (orthantSineRatio_measurable h sg freq).ennreal_ofReal
  have hG : G.map (p ∘ e)=(stdGaussian (Euc r)).prod (gaussianReal 0 1) := by
    rw [← Measure.map_map hp e.continuous.measurable]
    unfold G e p
    rw [native_referenceGaussian_blocks_independent,
      ← Measure.map_prod_map _ _ measurable_id (by unfold proj; fun_prop),Measure.map_id]
    exact congrArg (fun μ => (stdGaussian (Euc r)).prod μ)
      (Ambiguity.stdGaussian_map_coordinate (0 : Fin 1))
  have hOne := (orthantSinePrior_probability hh sg freq).measure_univ
  unfold orthantSinePrior at hOne
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hOne
  constructor
  unfold physicalSinePrior
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻ y, f ((p ∘ e) y) ∂G)=1
  rw [← lintegral_map hf (hp.comp e.continuous.measurable),hG]
  exact hOne

def physicalBridgeOrthantWeight (h t : ℝ) (j : Orthant r) (z : Euc r) : ℝ :=
  ∫ y, orthantMask h j y ∂Dense.PhysicalChannel.posterior (stdGaussian (Euc r)) t z

theorem physicalBridgeOrthantWeight_actual {t : ℝ} (ht : 0<t) (h : ℝ)
    (j : Orthant r) (z : Euc r) :
    physicalBridgeOrthantWeight h t j z =
      ∫ y, orthantMask h j ((1/(1+t)) • z+sqrt (t/(1+t)) • y) ∂stdGaussian (Euc r) := by
  rw [physicalBridgeOrthantWeight,native_gaussian_reference_bridge ht,
    integral_map (by fun_prop) (orthantMask_measurable _ _).aestronglyMeasurable]

theorem physicalBridgeOrthantWeights_sum_le {h t : ℝ} (hh : 0<h) (_ht : 0<t)
    (z : Euc r) : (∑ j, physicalBridgeOrthantWeight h t j z) ≤ 1 := by
  let P := Dense.PhysicalChannel.posterior (stdGaussian (Euc r)) t z
  let _ : IsProbabilityMeasure P := Dense.PhysicalChannel.isProbabilityMeasure_posterior
    (stdGaussian (Euc r)) t z
  have hI (j : Orthant r) : Integrable (orthantMask h j) P := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (orthantMask_measurable _ _).aestronglyMeasurable
    filter_upwards [] with y
    change |orthantMask h j y|≤1
    rw [abs_of_nonneg (orthantMask_nonneg _ _ _)]
    exact orthantMask_le_one _ _ _
  change (∑ j, ∫ y, orthantMask h j y ∂P)≤_
  rw [← integral_finsetSum _ (fun j _ => hI j)]
  have h := integral_mono (integrable_finsetSum _ (fun j _ => hI j)) (integrable_const (1:ℝ))
    (fun y => orthantMask_sum_le_one hh y)
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

theorem physicalSine_nativeDensityRatio {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (sg : Orthant r → Bool) (freq : Orthant r → ℝ) (y : Euc (r+1)) :
    nativeDensityRatio (stdGaussian (Euc (r+1))) (physicalSinePrior h sg freq) t y =
      1+(1/2:ℝ)*∑ j, physicalBridgeOrthantWeight h t j (physicalBlockSplit r 1 y).1 *
        (orthantSign (sg j)*exp (-(t/(1+t))*(freq j)^2/2)*
          sin (freq j*(physicalBlockSplit r 1 y).2 0/(1+t))) := by
  let p := physicalBlockSplit r 1 y
  let e := physicalBlockSplit r 1
  let G := stdGaussian (Euc (r+1))
  let P := Dense.PhysicalChannel.posterior (stdGaussian (Euc r)) t p.1
  let Q := Dense.PhysicalChannel.posterior (stdGaussian (Euc 1)) t p.2
  let _ : IsProbabilityMeasure P := Dense.PhysicalChannel.isProbabilityMeasure_posterior _ t p.1
  let _ : IsProbabilityMeasure Q := Dense.PhysicalChannel.isProbabilityMeasure_posterior _ t p.2
  let f₀ : Euc r × ℝ → ℝ := fun p => orthantSineRatio h sg freq p.1 p.2
  let f : Euc r × Euc 1 → ℝ := f₀ ∘ (fun p => (p.1,p.2 0))
  have hf₀ : Measurable f₀ := orthantSineRatio_measurable h sg freq
  have hf : Measurable f := hf₀.comp (measurable_ambientSineProject r)
  have hR := actual_gaussian_ratio_eq_posterior_mean G (physicalSinePriorRatio h sg freq)
    (physicalSinePriorRatio_measurable h sg freq) (fun z =>
      (by norm_num : (0:ℝ)≤1/2).trans
        (orthantSineRatio_interval hh sg freq (e z).1 ((e z).2 0)).1) ht y
  change nativeDensityRatio G (physicalSinePrior h sg freq) t y =
    ∫ z, f (e z) ∂Dense.PhysicalChannel.posterior G t y at hR
  rw [hR,← integral_map e.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  have hP : (Dense.PhysicalChannel.posterior G t y).map e=P.prod Q :=
    true_ambient_referenceGaussian_posterior_blocks r 1 ht y
  rw [hP]
  let A := fun j : Orthant r => orthantMask h j
  let B := fun (j : Orthant r) (x : Euc 1) => orthantSign (sg j)*sin (freq j*x 0)
  have hAB (j : Orthant r) : Measurable (fun w : Euc r × Euc 1 => A j w.1*B j w.2) := by
    exact ((orthantMask_measurable h j).comp measurable_fst).mul
      (show Measurable (fun w : Euc r × Euc 1 => orthantSign (sg j)*sin (freq j*w.2 0)) by fun_prop)
  have hI (j : Orthant r) : Integrable (fun w : Euc r × Euc 1 => A j w.1*B j w.2) (P.prod Q) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (hAB j).aestronglyMeasurable
    filter_upwards [] with w
    have hS : |orthantSign (sg j)|=1 := by cases sg j <;> simp [orthantSign]
    change |A j w.1 * (orthantSign (sg j)*sin (freq j*w.2 0))|≤1
    rw [abs_mul,abs_mul,abs_of_nonneg (orthantMask_nonneg _ _ _),hS,one_mul]
    exact (mul_le_of_le_one_right (orthantMask_nonneg _ _ _) (abs_sin_le_one _)).trans
      (orthantMask_le_one _ _ _)
  have hF : f=fun w => 1+(1/2:ℝ)*∑ j, A j w.1*B j w.2 := by
    funext w
    change 1+(1/2:ℝ)*∑ j, A j w.1*orthantSign (sg j)*sin (freq j*w.2 0)=_
    simp only [B,mul_assoc]
  have hS : Integrable (fun w => (1/2:ℝ)*∑ j, A j w.1*B j w.2) (P.prod Q) :=
    (integrable_finsetSum Finset.univ (fun j _ => hI j)).const_mul _
  rw [hF,integral_add (integrable_const (1:ℝ)) hS,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_finsetSum _ (fun j _ => hI j)]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_prod_mul (A j) (B j)]
  unfold B
  rw [integral_const_mul]
  change (∫ y, A j y ∂P)*(orthantSign (sg j)*
    (∫ x : Euc 1, sin (freq j*x 0) ∂Dense.PhysicalChannel.posterior (stdGaussian (Euc 1)) t p.2))=_
  rw [actual_gaussian_bridge_payload_sine (0 : Fin 1) (freq j) ht p.2,mul_assoc]
  rfl

end
end DiffusionLower.Revision20261203
