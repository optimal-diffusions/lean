import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Cauchy--Schwarz in the exact second-moment form used for both the
truncation bias and the weighted information-density tail in Appendix O. -/

open MeasureTheory

namespace DiffusionLower.CurrentManuscript

theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ y, f y * g y ∂μ) ^ 2 ≤ (∫ y, f y ^ 2 ∂μ) * ∫ y, g y ^ 2 ∂μ := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] at h
  have hi := norm_integral_le_integral_norm (μ := μ) (fun y => f y * g y)
  simp only [Real.norm_eq_abs, abs_mul] at hi
  have hh := hi.trans h
  have hsq := (sq_le_sq₀ (abs_nonneg (∫ y, f y * g y ∂μ)) (by positivity)).mpr hh
  rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hsq
  exact hsq

/-- A tail-weight integral is bounded by the square root of its second
moment times the probability of the actual event. -/
theorem setIntegral_le_sqrt_second_moment {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {F : α → ℝ}
    (hF : MemLp F 2 μ) (_hF0 : ∀ y, 0 ≤ F y) {E : Set α} (hE : MeasurableSet E) :
    (∫ y in E, F y ∂μ) ≤ Real.sqrt (∫ y, F y ^ 2 ∂μ) * Real.sqrt (μ.real E) := by
  classical
  have hI : MemLp (E.indicator (fun _ : α => (1 : ℝ))) 2 μ :=
    (memLp_const 1).indicator hE
  have h := integral_mul_sq_le hF hI
  have hleft : (fun y => F y * E.indicator (fun _ : α => (1 : ℝ)) y) = E.indicator F := by
    funext y
    by_cases hy : y ∈ E <;> simp [hy]
  have hright : (fun y => (E.indicator (fun _ : α => (1 : ℝ)) y) ^ 2) =
      E.indicator (fun _ => (1 : ℝ)) := by
    funext y
    by_cases hy : y ∈ E <;> simp [hy]
  rw [hleft, integral_indicator hE, hright, integral_indicator hE, integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at h
  rw [← Real.sqrt_mul (integral_nonneg (fun y => sq_nonneg (F y)))]
  exact Real.le_sqrt_of_sq_le h

end DiffusionLower.CurrentManuscript
