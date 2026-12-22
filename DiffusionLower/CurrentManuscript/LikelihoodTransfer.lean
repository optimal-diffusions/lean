import DiffusionLower.CurrentManuscript.LikelihoodTruncation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exact posterior change-of-measure identities for likelihood truncation.
These use the actual weighted law, not an independently supplied posterior.
-/

noncomputable section
open MeasureTheory

namespace DiffusionLower.CurrentManuscript
open SquareRoot.ImportanceCutoff

theorem truncated_mean_change_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {m : ℕ} (W : α → ℝ) (f : α → EuclideanSpace ℝ (Fin m))
    (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y) (A : ℝ) :
    (∫ y, truncatedWeightedVector W f A y ∂μ) =
      ∫ y in {y | W y ≤ A}, f y ∂weightedLaw μ W := by
  rw [← integral_indicator (measurableSet_le hW measurable_const),
    integral_weightedLaw μ hW hW0]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : W y ≤ A <;> simp [truncatedWeightedVector, hy]

theorem discarded_likelihood_change_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (W : α → ℝ) (hW : Measurable W) (hWp : ∀ y, 0 < W y) (A : ℝ) :
    (∫ y, if A < W y then A / W y else 0 ∂weightedLaw μ W) =
      A * μ.real {y | A < W y} := by
  rw [integral_weightedLaw μ hW (fun y => (hWp y).le)]
  have he : (fun y => W y • (if A < W y then A / W y else 0)) =
      {y | A < W y}.indicator (fun _ => A) := by
    funext y
    by_cases hy : A < W y
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left hy, smul_eq_mul]
      field_simp [(hWp y).ne']
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right hy, smul_zero]
  rw [he, integral_indicator (measurableSet_lt measurable_const hW), integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul]
  ring

theorem truncated_energy_change_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {m : ℕ} (W : α → ℝ) (f : α → EuclideanSpace ℝ (Fin m))
    (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y) {A : ℝ} (hA : 0 < A) :
    (∫ y, ‖truncatedWeightedVector W f A y‖ ^ 2 ∂μ) =
      A * ∫ y, (if W y ≤ A then W y / A else 0) * ‖f y‖ ^ 2 ∂weightedLaw μ W := by
  rw [integral_weightedLaw μ hW hW0, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : W y ≤ A
  · simp only [truncatedWeightedVector, ite_eq_left hy, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hW0 y), mul_pow, smul_eq_mul]
    field_simp [hA.ne']
  · simp only [truncatedWeightedVector, ite_eq_right hy, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_mul, smul_zero, mul_zero]

/-- Each one-sided likelihood ratio is precisely the exponential distance
kernel on its own side of the logarithmic cutoff. -/
theorem likelihood_kernels_le_exponential {W A : ℝ} (hW : 0 < W) (hA : 0 < A) :
    (if A < W then A / W else 0) ≤ Real.exp (-|Real.log W - Real.log A|) ∧
    (if W ≤ A then W / A else 0) ≤ Real.exp (-|Real.log W - Real.log A|) := by
  constructor
  · split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hA h.le)), neg_sub,
        Real.exp_sub, Real.exp_log hA, Real.exp_log hW]
    · positivity
  · split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hW h)), neg_neg,
        Real.exp_sub, Real.exp_log hW, Real.exp_log hA]
    · positivity

/-- The actual iid weighted-average probability is bounded by two posterior
kernel integrals. The same logarithmic kernel controls discarded weights and
the second moment of the retained average. -/
theorem likelihood_average_probability_kernel {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m n : ℕ}
    (W : α → ℝ) (f : α → EuclideanSpace ℝ (Fin m))
    (hW : Measurable W) (hWp : ∀ y, 0 < W y) (hWi : Integrable W μ)
    (hW1 : ∫ y, W y ∂μ = 1) (hf : Measurable f)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ y, ‖f y‖ ≤ C)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r) (hn : 0 < n)
    (hmean : ‖∫ y, truncatedWeightedVector W f A y ∂μ‖ ≤ r / 2) :
    (iidLaw μ n).real {X | r < ‖weightedAverage W f n X‖} ≤
      ((n : ℝ) / A) * (∫ y, Real.exp (-|Real.log (W y) - Real.log A|) ∂weightedLaw μ W) +
      (4 * A / ((n : ℝ) * r ^ 2)) *
        ∫ y, Real.exp (-|Real.log (W y) - Real.log A|) * ‖f y‖ ^ 2 ∂weightedLaw μ W := by
  let ν := weightedLaw μ W
  let := weightedLaw_isProbabilityMeasure μ hWi (fun y => (hWp y).le) hW1
  let K := fun y => Real.exp (-|Real.log (W y) - Real.log A|)
  let H := fun y => if A < W y then A / W y else 0
  let L := fun y => if W y ≤ A then W y / A else 0
  have hK : Measurable K := by dsimp only [K]; fun_prop
  have hK1 (y : α) : ‖K y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (abs_nonneg _))).trans_eq Real.exp_zero
  have hKI : Integrable K ν := (MemLp.of_bound (p := 2) hK.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hK1)).integrable (by norm_num)
  have hHK (y : α) : H y ≤ K y := (likelihood_kernels_le_exponential (hWp y) hA).1
  have hLK (y : α) : L y ≤ K y := (likelihood_kernels_le_exponential (hWp y) hA).2
  have hH0 (y : α) : 0 ≤ H y := by
    dsimp only [H]
    split_ifs
    · exact div_nonneg hA.le (hWp y).le
    · exact le_rfl
  have hL0 (y : α) : 0 ≤ L y := by
    dsimp only [L]
    split_ifs
    · exact div_nonneg (hWp y).le hA.le
    · exact le_rfl
  have hHm : Measurable H := Measurable.ite (measurableSet_lt measurable_const hW)
    (measurable_const.div hW) measurable_const
  have hLm : Measurable L := Measurable.ite (measurableSet_le hW measurable_const)
    (hW.div_const A) measurable_const
  have hHI : Integrable H ν := hKI.mono_nonneg hHm.aestronglyMeasurable
    (Filter.Eventually.of_forall hH0) (Filter.Eventually.of_forall hHK)
  have hF2 : Integrable (fun y => ‖f y‖ ^ 2) ν :=
    (Dense.bounded_vector_memLp_two ν hf C hC).integrable_norm_pow (by norm_num)
  have hKFI : Integrable (fun y => K y * ‖f y‖ ^ 2) ν :=
    hF2.bdd_mul hK.aestronglyMeasurable (Filter.Eventually.of_forall hK1)
  have hLFI : Integrable (fun y => L y * ‖f y‖ ^ 2) ν :=
    hKFI.mono_nonneg ((hLm.mul (hf.norm.pow_const 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => mul_nonneg (hL0 y) (sq_nonneg _))
      (Filter.Eventually.of_forall fun y => mul_le_mul_of_nonneg_right (hLK y) (sq_nonneg _))
  have hhigh : (n : ℝ) * μ.real {y | A < W y} ≤ ((n : ℝ) / A) * ∫ y, K y ∂ν := by
    have hi := integral_mono hHI hKI hHK
    have he := discarded_likelihood_change_measure μ W hW hWp A
    have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ (n : ℝ) / A by positivity)
    rw [he] at hm
    convert hm using 1
    field_simp
  have hlow : 4 * (∫ y, ‖truncatedWeightedVector W f A y‖ ^ 2 ∂μ) /
      ((n : ℝ) * r ^ 2) ≤ (4 * A / ((n : ℝ) * r ^ 2)) * ∫ y, K y * ‖f y‖ ^ 2 ∂ν := by
    rw [truncated_energy_change_measure μ W f hW (fun y => (hWp y).le) hA]
    have hi := integral_mono hLFI hKFI
      (fun y => mul_le_mul_of_nonneg_right (hLK y) (sq_nonneg _))
    have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ 4 * A / ((n : ℝ) * r ^ 2) by positivity)
    convert hm using 1
    ring
  exact (likelihood_average_probability_truncate μ W f hW (fun y => (hWp y).le)
    hf C hC0 hC hA hr hn hmean).trans (add_le_add hhigh hlow)

end DiffusionLower.CurrentManuscript
