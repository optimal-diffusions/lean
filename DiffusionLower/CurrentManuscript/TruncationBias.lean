import DiffusionLower.CurrentManuscript.TailMoment
import Mathlib.Probability.Moments.Variance

/-! Covariance controls the actual bias introduced by likelihood truncation.
The proof tests in the direction of the bias itself, so no dimension factor
or choice of a unit vector enters the bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace DiffusionLower.CurrentManuscript

theorem covariance_truncation_bias {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {m : ℕ}
    {f : α → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 μ)
    (hzero : ∫ y, f y ∂μ = 0)
    (hcov : ∀ v, (∫ y, (inner ℝ v (f y)) ^ 2 ∂μ) ≤ ‖v‖ ^ 2)
    {E : Set α} (hE : MeasurableSet E) :
    ‖∫ y in E, f y ∂μ‖ ^ 2 ≤ μ.real E * (1 - μ.real E) := by
  classical
  let B := ∫ y in E, f y ∂μ
  let a := μ.real E
  let q := E.indicator (fun _ : α => (1 : ℝ))
  let p := fun y => inner ℝ B (f y)
  have hfI : Integrable f μ := hf.integrable (by norm_num)
  have hp : MemLp p 2 μ := hf.const_inner B
  have hq : MemLp q 2 μ := (memLp_const 1).indicator hE
  have hqa : (∫ y, q y ∂μ) = a := by
    rw [integral_indicator hE, integral_const, measureReal_restrict_apply_univ]
    simp only [a, smul_eq_mul, mul_one]
  have hq2 : (∫ y, q y ^ 2 ∂μ) = a := by
    have he : (fun y => q y ^ 2) = q := by
      funext y
      by_cases hy : y ∈ E <;> simp [q, hy]
    rw [he, hqa]
  have hcenter : (∫ y, (q y - a) ^ 2 ∂μ) = a * (1 - a) := by
    have hv := variance_eq_sub hq
    rw [variance_eq_integral hq.aemeasurable, hqa] at hv
    simp only [Pi.pow_apply] at hv
    rw [hq2] at hv
    simpa only [Pi.pow_apply] using hv.trans (by ring)
  have hp0 : (∫ y, p y ∂μ) = 0 := by
    change (∫ y, inner ℝ B (f y) ∂μ) = 0
    rw [integral_inner hfI, hzero, inner_zero_right]
  have hpq : (∫ y, p y * q y ∂μ) = ‖B‖ ^ 2 := by
    have he : (fun y => p y * q y) = fun y => inner ℝ B (E.indicator f y) := by
      funext y
      by_cases hy : y ∈ E <;> simp [p, q, hy]
    rw [he, integral_inner (hfI.indicator hE), integral_indicator hE]
    exact real_inner_self_eq_norm_sq B
  have hpc : (∫ y, p y * (q y - a) ∂μ) = ‖B‖ ^ 2 := by
    simp_rw [mul_sub]
    have hprod : Integrable (fun y => p y * q y) μ := hp.integrable_mul hq
    rw [integral_sub hprod ((hp.integrable (by norm_num)).mul_const a),
      integral_mul_const, hp0, zero_mul, sub_zero, hpq]
  have hcs := integral_mul_sq_le hp (hq.sub (memLp_const a))
  simp only [Pi.sub_apply] at hcs
  rw [hpc, hcenter] at hcs
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have ha : 0 ≤ a * (1 - a) := mul_nonneg ha0 (sub_nonneg.mpr ha1)
  have hbound := hcs.trans (mul_le_mul_of_nonneg_right (hcov B) ha)
  change ‖B‖ ^ 2 ≤ a * (1 - a)
  by_cases hB : ‖B‖ = 0
  · simpa only [hB, zero_pow (by norm_num : 2 ≠ 0)] using ha
  · have hB2 : 0 < ‖B‖ ^ 2 := sq_pos_of_ne_zero hB
    apply (mul_le_mul_iff_right₀ hB2).mp
    convert hbound using 1
    ring

end DiffusionLower.CurrentManuscript
