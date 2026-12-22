import DiffusionLower.Revision20261203.PreprocessingSineExperimentFresh
import DiffusionLower.Revision20261203.PreprocessingSineFreshRate
import DiffusionLower.Revision20261203.PreprocessingSineNoisyTest
import DiffusionLower.Revision20261203.PreprocessingConditionalMetricKernels

/-! A finite hard-family lower bound for genuine preprocessing and
conditional output TV, using the native small-smoothing signed test. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4200000

namespace SineExperiment
variable {r k N : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]
variable (E : SineExperiment r k N Ω S)

def targetKernel (δ : ℝ) : Kernel (SineHistory r k N Ω) (SineReply r) :=
  ⟨E.target δ,by
    let f : SineBooks r k → Measure (SineReply r) :=
      fun p => (smoothed (E.prior p) δ).map physicalSineCoordinates
    have hF : Measurable f := measurable_of_countable f
    exact hF.comp measurable_snd⟩

theorem targetKernel_markov (δ : ℝ) (hh : 0<E.mask) : IsMarkovKernel (E.targetKernel δ) := by
  refine ⟨fun p => ?_⟩
  let _ : IsProbabilityMeasure (E.prior p.2) := physicalSinePrior_probability hh _ _
  let _ : IsProbabilityMeasure (smoothed (E.prior p.2) δ) := isProbabilityMeasure_smoothed _ _
  exact (Measure.isProbabilityMeasure_map_iff physicalSineCoordinates_measurable.aemeasurable).2
    inferInstance

def outputKernel (F : SineFresh r N S Λ) (fresh : Measure Λ) [IsProbabilityMeasure fresh] :
    Kernel (SineHistory r k N Ω) (SineReply r) := ⟨E.conditionalOutput F fresh,by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hG := measurable_measure_prodMk_left (ν:=fresh) ((E.measurable_output F) hs)
  have he (p : SineHistory r k N Ω) :
      E.conditionalOutput F fresh p s = fresh (Prod.mk p ⁻¹' ((E.output F) ⁻¹' s)) :=
    Measure.map_apply ((E.measurable_output F).comp measurable_prodMk_left) hs
  simp_rw [he]
  exact hG⟩

instance outputKernel_markov (F : SineFresh r N S Λ) (fresh : Measure Λ)
    [IsProbabilityMeasure fresh] : IsMarkovKernel (E.outputKernel F fresh) :=
  ⟨E.conditionalOutput_probability F fresh⟩

def conditionalTV (δ : ℝ) (hh : 0<E.mask) (F : SineFresh r N S Λ) (fresh : Measure Λ)
    [IsProbabilityMeasure fresh] (b : SineHistory r k N Ω) : ℝ :=
  let _ := E.targetKernel_markov δ hh
  totalVariationDistance ((E.targetKernel δ) b) ((E.outputKernel F fresh) b)

theorem orthant_card : Fintype.card (Orthant r)=2^r := by simp

theorem test_target_floor (δ : ℝ≥0) (hδ : (δ:ℝ)≤1) (hh : 0<E.mask)
    (hFreq : ∀ i, 3≤E.frequency i ∧ (δ:ℝ)*(E.frequency i)^2≤1/100)
    (p : SineHistory r k N Ω) :
    (1/5:ℝ)*(1-((E.exposure p).card:ℝ)/Fintype.card (Orthant r)-4*(r:ℝ)*E.mask)-
        4*(r:ℝ)*sqrt (δ:ℝ)
      ≤ ∫ y, E.test δ (p,y) ∂(E.target δ p) := by
  let U := Finset.univ \ E.exposure p
  let sg := fun j : Orthant r => (p.2 j).1
  let freq := fun j : Orthant r => E.frequency (p.2 j).2
  let f := sineSignedTest sg freq δ U
  have hMap : (∫ y, f y ∂(E.target δ p)) =
      ∫ y, f (physicalSineCoordinates y) ∂smoothed (physicalSinePrior E.mask sg freq) (δ:ℝ) :=
    integral_map physicalSineCoordinates_measurable.aemeasurable
      (sineSignedTest_measurable _ _ _ _).aestronglyMeasurable
  change _ ≤ ∫ y, f y ∂(E.target δ p)
  rw [hMap]
  have h1 := sineSignedTest_actual_endpoint_lower hh sg freq U δ hδ (fun j => hFreq (p.2 j).2)
  refine le_trans ?_ h1
  have hcard : (U.card:ℝ)=(Fintype.card (Orthant r):ℝ)-((E.exposure p).card:ℝ) := by
    have H : U.card+(E.exposure p).card=Fintype.card (Orthant r) := by
      unfold U
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    have HR : (U.card:ℝ)+((E.exposure p).card:ℝ)=(Fintype.card (Orthant r):ℝ) := by exact_mod_cast H
    linarith only [HR]
  have he : (U.card:ℝ)*(1/2:ℝ)^r=1-((E.exposure p).card:ℝ)/Fintype.card (Orthant r) := by
    rw [hcard,show Fintype.card (Orthant r)=2^r from orthant_card,div_pow,one_pow]
    push_cast
    field_simp
  rw [he]

theorem actual_sine_finite_preprocessing_TV_lower
    (F : SineFresh r N S Λ) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh] (δ : ℝ≥0) (hk : 0<k)
    (hh : 0<E.mask) (hLo : 0<E.cutoffLo) (hHi : 0<E.cutoffHi) (hM : 0<E.minFreq)
    (hB : 1<E.spacing) (hSep : E.cutoffHi<E.spacing*E.cutoffLo) (hδ : (δ:ℝ)≤1)
    (hFreq : ∀ i, 3≤E.frequency i ∧ (δ:ℝ)*(E.frequency i)^2≤1/100)
    (hStrip : (r:ℝ)*E.mask≤1/100) (hNoise : (r:ℝ)*sqrt (δ:ℝ)≤1/400)
    {P : ℝ≥0∞} (hP : (N:ℝ≥0∞)+P≤(Fintype.card (Orthant r):ℝ≥0∞)/4) :
    let ν : Measure (SineHistory r k N Ω) := randomHistory offline
    (∫⁻ p, E.offlineCost p ∂ν)≤P →
    (∫ p, E.conditionalTV δ hh F fresh p ∂ν)≤1/100 →
    ENNReal.ofReal ((k:ℝ)/120)≤∫⁻ p, E.onlineCost F p ∂(ν.prod fresh) := by
  intro ν hPaid hAcc
  let _ : IsProbabilityMeasure ν := randomHistory_probability offline hk
  let p : SineHistory r k N Ω → ℝ :=
    fun b => ∫ y, E.test δ (b,y) ∂(E.target δ b)
  let a : SineHistory r k N Ω → ℝ :=
    fun b => ∫ y, E.test δ (b,y) ∂(E.conditionalOutput F fresh b)
  let seen : SineHistory r k N Ω → ℝ :=
    fun b => ((E.exposure b).card:ℝ)/Fintype.card (Orthant r)
  let tv : SineHistory r k N Ω → ℝ :=
    E.conditionalTV δ hh F fresh
  let q := ∫⁻ b, E.onlineCost F b ∂(ν.prod fresh)
  by_cases hQ : q=∞
  · change _≤q
    rw [hQ]
    exact le_top
  let _ := E.targetKernel_markov δ hh
  have hTV : Integrable tv ν :=
    integrable_conditional_TV_kernel ν (E.targetKernel δ) (E.outputKernel F fresh)
  let g : SineHistory r k N Ω → SineReply r → ℝ := fun b y => E.test δ (b,y)
  have hTest : StronglyMeasurable (Function.uncurry g) := (E.measurable_test δ).stronglyMeasurable
  have hi (K : Kernel (SineHistory r k N Ω) (SineReply r)) [IsMarkovKernel K] :
      Integrable (fun b => ∫ y, g b y ∂K b) ν := by
    apply (integrable_const (1:ℝ)).mono' (hTest.integral_kernel_prod_right (κ:=K)).aestronglyMeasurable
    filter_upwards [] with b
    have hm : Measurable (fun y => ‖g b y‖) :=
      ((E.measurable_test δ).comp (measurable_const.prodMk measurable_id)).norm
    have hn : Integrable (fun y => ‖g b y‖) (K b) :=
      (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Real.norm_eq_abs]
          exact E.abs_test_le_one δ (b,y))
    have hBound : (∫ y, ‖g b y‖ ∂K b)≤1 :=
      (integral_mono hn (integrable_const (1:ℝ)) (fun y => by
        simpa only [Real.norm_eq_abs] using E.abs_test_le_one δ (b,y))).trans_eq
          (by rw [integral_const,probReal_univ,one_smul])
    exact (norm_integral_le_integral_norm (g b)).trans hBound
  have hp : Integrable p ν := hi (E.targetKernel δ)
  have ha : Integrable a ν := hi (E.outputKernel F fresh)
  have hSeen := E.average_exposed_share offline hk hPaid hP
  have hSeenInt : Integrable seen ν := exposure_fraction_integrable ν E.exposure E.measurable_exposure_cells
  have hMask (b : SineHistory r k N Ω) :
      (1/5:ℝ)*(1-seen b-4*(r:ℝ)*E.mask)-4*(r:ℝ)*sqrt (δ:ℝ)≤p b :=
    E.test_target_floor δ hδ hh hFreq b
  have hComp (b : SineHistory r k N Ω) : p b-a b≤2*tv b := by
    let _ : IsProbabilityMeasure (E.target δ b) := inferInstanceAs
      (IsProbabilityMeasure ((E.targetKernel δ) b))
    let _ := E.conditionalOutput_probability F fresh b
    exact (le_abs_self _).trans (signed_test_abs_integral_gap_le_two_tv (E.target δ b)
      (E.conditionalOutput F fresh b) _ ((E.measurable_test δ).comp (measurable_const.prodMk measurable_id))
      (fun y => E.abs_test_le_one δ (b,y)))
  have hCount := E.conditional_actual_fresh_test F offline fresh δ hk hh hLo hHi hM hB hSep hQ
  exact small_smoothing_true_count_lower ν p a seen tv hk hQ hp ha hSeenInt hTV
    hMask hComp hSeen hAcc hStrip hNoise hCount

end SineExperiment
end
end DiffusionLower.Revision20261203
