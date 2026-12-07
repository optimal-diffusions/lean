import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp

/-! # Exact centered squared-Gaussian moment generating function

This computes the actual Gaussian density integral. Its strictly positive
finite value proves genuine integrability; no MGF certificate is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real

namespace SqrtDiffusion.Tests

/-- Exact scalar Gaussian integral at every parameter below the true singularity. -/
theorem integral_exp_centered_gaussian_sq (θ : ℝ) (hθ : θ < 1 / 2) :
    (∫ x : ℝ, Real.exp (θ * (x ^ 2 - 1)) ∂gaussianReal 0 1) =
      Real.exp (-θ) / Real.sqrt (1 - 2 * θ) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (θ * (x ^ 2 - 1)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-θ)) * Real.exp (-(1 / 2 - θ) * x ^ 2) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, one_div]
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian]
  have hden : 0 < 1 - 2 * θ := by linarith
  have heq : Real.pi / (1 / 2 - θ) = (2 * Real.pi) / (1 - 2 * θ) := by field_simp
  rw [heq, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.sqrt_pos.mpr hden).ne']

/-- Genuine integrability follows from the computed strictly positive value. -/
theorem integrable_exp_centered_gaussian_sq (θ : ℝ) (hθ : θ < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (θ * (x ^ 2 - 1))) (gaussianReal 0 1) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_exp_centered_gaussian_sq θ hθ]
  exact (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by linarith))).ne'

end SqrtDiffusion.Tests
