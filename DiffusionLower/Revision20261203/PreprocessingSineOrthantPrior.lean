import DiffusionLower.Revision20261203.PreprocessingSineOrthantAnalytic
import DiffusionLower.Dense.Grid
import DiffusionLower.Model.Basic

/-! The literal orthant sinusoidal prior. It is a legitimate probability
on the actual Gaussian label/payload product and its label marginal is
unchanged; therefore a training observation exposes only its generating
orthant before terminal Gaussian smoothing. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {r : ℕ}
abbrev Orthant (r : ℕ) := Fin r → Bool

def orthantSign (b : Bool) : ℝ := if b then 1 else -1

def trueOrthant (z : Euc r) : Orthant r := fun i => decide (0 ≤ z i)

def orthantMask (h : ℝ) (j : Orthant r) (z : Euc r) : ℝ :=
  ∏ i, Dense.cutoff (orthantSign (j i)*z i/h)

theorem orthantMask_nonneg (h : ℝ) (j : Orthant r) (z : Euc r) :
    0 ≤ orthantMask h j z := Finset.prod_nonneg (fun i _ => Dense.cutoff_nonneg (orthantSign (j i)*z i/h))

theorem orthantMask_le_one (h : ℝ) (j : Orthant r) (z : Euc r) :
    orthantMask h j z ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => Dense.cutoff_nonneg (orthantSign (j i)*z i/h))
    (fun i _ => Dense.cutoff_le_one (orthantSign (j i)*z i/h))

theorem orthantMask_measurable (h : ℝ) (j : Orthant r) : Measurable (orthantMask h j) := by
  apply Finset.measurable_prod
  intro i hi
  apply Dense.contDiff_cutoff.continuous.measurable.comp
  exact ((continuous_const.mul (by fun_prop : Continuous (fun z : Euc r => z i))).div_const _).measurable

theorem orthantMask_eq_zero_of_other {h : ℝ} (hh : 0 < h) (z : Euc r)
    {j : Orthant r} (hj : j ≠ trueOrthant z) : orthantMask h j z=0 := by
  classical
  have hne : ∃ i, j i ≠ trueOrthant z i := by
    by_contra! H
    exact hj (funext H)
  obtain ⟨i,hi⟩ := hne
  have hs : orthantSign (j i)*z i ≤ 0 := by
    unfold trueOrthant at hi
    by_cases h : 0 ≤ z i
    · have hj' : j i=false := Bool.eq_false_of_not_eq_true (by simpa only [decide_eq_true h] using hi)
      simp [orthantSign,hj',h]
    · have hj' : j i=true := Bool.eq_true_of_not_eq_false (by simpa only [decide_eq_false h] using hi)
      simp [orthantSign,hj',le_of_lt (lt_of_not_ge h)]
  unfold orthantMask
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact Dense.cutoff_of_le_one ((div_nonpos_of_nonpos_of_nonneg hs hh.le).trans zero_le_one)

theorem orthantMask_sum_le_one {h : ℝ} (hh : 0 < h) (z : Euc r) :
    (∑ j : Orthant r, orthantMask h j z) ≤ 1 := by
  classical
  rw [Finset.sum_eq_single (trueOrthant z)]
  · exact orthantMask_le_one _ _ _
  · intro j hj hne
    exact orthantMask_eq_zero_of_other hh z hne
  · simp

def orthantSineRatio (h : ℝ) (sg : Orthant r → Bool) (frequency : Orthant r → ℝ)
    (z : Euc r) (x : ℝ) : ℝ :=
  1+(1/2:ℝ)*∑ j, orthantMask h j z*orthantSign (sg j)*sin (frequency j*x)

theorem orthantSineRatio_interval {h : ℝ} (hh : 0 < h)
    (sg : Orthant r → Bool) (frequency : Orthant r → ℝ) (z : Euc r) (x : ℝ) :
    orthantSineRatio h sg frequency z x∈Icc (1/2:ℝ) (3/2) := by
  have H : |∑ j, orthantMask h j z*orthantSign (sg j)*sin (frequency j*x)| ≤ 1 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum ?_).trans (orthantMask_sum_le_one hh z)
    intro j hj
    rw [abs_mul,abs_mul,abs_of_nonneg (orthantMask_nonneg h j z)]
    have hOne : |orthantSign (sg j)|=1 := by cases sg j <;> simp [orthantSign]
    rw [hOne,mul_one]
    exact mul_le_of_le_one_right (orthantMask_nonneg _ _ _) (abs_sin_le_one _)
  obtain ⟨ha,hb⟩ := abs_le.1 H
  exact ⟨by unfold orthantSineRatio; linarith,by unfold orthantSineRatio; linarith⟩

theorem orthantSineRatio_measurable (h : ℝ) (sg : Orthant r → Bool) (frequency : Orthant r → ℝ) :
    Measurable (fun p : Euc r × ℝ => orthantSineRatio h sg frequency p.1 p.2) := by
  unfold orthantSineRatio
  apply measurable_const.add
  apply (measurable_const (a:=(1/2:ℝ))).mul
  apply Finset.measurable_sum
  intro j hj
  exact (((orthantMask_measurable h j).comp measurable_fst).mul_const _).mul
    (continuous_sin.measurable.comp (measurable_const.mul measurable_snd))

def orthantSinePrior (h : ℝ) (sg : Orthant r → Bool) (frequency : Orthant r → ℝ) :
    Measure (Euc r × ℝ) :=
  ((stdGaussian (Euc r)).prod (gaussianReal 0 1)).withDensity
    (fun p => ENNReal.ofReal (orthantSineRatio h sg frequency p.1 p.2))

private theorem orthantSineRatio_x_mean (h : ℝ) (sg : Orthant r → Bool)
    (frequency : Orthant r → ℝ) (z : Euc r) :
    (∫ x, orthantSineRatio h sg frequency z x ∂gaussianReal 0 1)=1 := by
  have hSin (a : ℝ) : Integrable (fun x => sin (a*x)) (gaussianReal 0 1) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
    exact Filter.Eventually.of_forall (fun x => abs_sin_le_one _)
  have hI (j : Orthant r) : Integrable (fun x => orthantMask h j z *
      orthantSign (sg j)*sin (frequency j*x)) (gaussianReal 0 1) :=
    (hSin _).const_mul _
  unfold orthantSineRatio
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ (fun i _ => hI i)).const_mul _),
    integral_const,integral_const_mul,integral_finsetSum _ (fun i _ => hI i)]
  simp_rw [integral_const_mul,integral_gaussian_sine]
  simp

theorem orthantSinePrior_label_marginal {h : ℝ} (hh : 0 < h)
    (sg : Orthant r → Bool) (frequency : Orthant r → ℝ) :
    (orthantSinePrior h sg frequency).map Prod.fst=stdGaussian (Euc r) := by
  ext E hE
  let F := fun p : Euc r × ℝ => orthantSineRatio h sg frequency p.1 p.2
  have hF : Measurable F := orthantSineRatio_measurable h sg frequency
  have hEF := hE.preimage (measurable_fst : Measurable (Prod.fst : Euc r × ℝ → Euc r))
  let g := fun p => ENNReal.ofReal (F p)
  have hg : Measurable g := hF.ennreal_ofReal
  rw [Measure.map_apply measurable_fst hE,orthantSinePrior,withDensity_apply _ hEF]
  change (∫⁻ p in Prod.fst ⁻¹' E, g p ∂(stdGaussian (Euc r)).prod (gaussianReal 0 1))=_
  rw [← lintegral_indicator hEF,lintegral_prod _ (hg.indicator hEF).aemeasurable,← lintegral_indicator_one hE]
  apply lintegral_congr
  intro z
  by_cases hz : z∈E
  · rw [indicator_of_mem hz]
    have hEq (x : ℝ) : (Prod.fst ⁻¹' E).indicator g (z,x)=g (z,x) :=
      indicator_of_mem (show (z,x) ∈ Prod.fst ⁻¹' E from hz) _
    simp_rw [hEq]
    have hI : Integrable (fun x => F (z,x)) (gaussianReal 0 1) := by
      apply Integrable.mono' (integrable_const (3/2:ℝ)) (hF.comp measurable_prodMk_left).aestronglyMeasurable
      filter_upwards [] with x
      have H := orthantSineRatio_interval hh sg frequency z x
      have hp : 0 ≤ orthantSineRatio h sg frequency z x := (by norm_num : (0:ℝ)≤1/2).trans H.1
      exact (abs_of_nonneg hp).le.trans H.2
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun x => by
      exact (by norm_num : (0:ℝ)≤1/2).trans (orthantSineRatio_interval hh sg frequency z x).1)),
      orthantSineRatio_x_mean,ENNReal.ofReal_one]
    rfl
  · have hEq (x : ℝ) : (Prod.fst ⁻¹' E).indicator g (z,x)=0 :=
      indicator_of_notMem (show (z,x) ∉ Prod.fst ⁻¹' E from hz) _
    simp_rw [hEq]
    simp [hz]

theorem orthantSinePrior_probability {h : ℝ} (hh : 0 < h)
    (sg : Orthant r → Bool) (frequency : Orthant r → ℝ) :
    IsProbabilityMeasure (orthantSinePrior h sg frequency) := by
  rw [← Measure.isProbabilityMeasure_map_iff (f:=Prod.fst) measurable_fst.aemeasurable,
    orthantSinePrior_label_marginal hh]
  infer_instance

end
end DiffusionLower.Revision20261203
