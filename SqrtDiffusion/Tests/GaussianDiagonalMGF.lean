import SqrtDiffusion.Tests.GaussianSquareCumulant
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Pi

/-! # Actual independent diagonal Gaussian quadratic moment generating functions -/

noncomputable section
open MeasureTheory ProbabilityTheory Real

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]

def diagonalCenteredQuadratic (weights : ι → ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, weights i * (g i ^ 2 - 1)

theorem measurable_diagonalCenteredQuadratic (weights : ι → ℝ) :
    Measurable (diagonalCenteredQuadratic weights) := by
  unfold diagonalCenteredQuadratic
  fun_prop

/-- Exact finite-product MGF for the actual standard Gaussian, including empty coordinates. -/
theorem integral_exp_diagonalCenteredQuadratic (weights : ι → ℝ) (θ : ℝ)
    (hθ : ∀ i, θ * weights i < 1 / 2) :
    (∫ g, Real.exp (θ * diagonalCenteredQuadratic weights g) ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ∏ i, Real.exp (-θ * weights i) / Real.sqrt (1 - 2 * θ * weights i) := by
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
    (show AEStronglyMeasurable (fun g : EuclideanSpace ℝ ι => Real.exp (θ * diagonalCenteredQuadratic weights g)) _ from
      ((measurable_diagonalCenteredQuadratic weights).const_mul θ |>.exp).aestronglyMeasurable)]
  simp only [diagonalCenteredQuadratic, Finset.mul_sum]
  simp_rw [← mul_assoc, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun (i : ι) (x : ℝ) => Real.exp ((θ * weights i) * (x ^ 2 - 1)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_exp_centered_gaussian_sq (θ * weights i) (hθ i)]
  congr 2 <;> ring

/-- The exact positive finite MGF ensures genuine integrability under the actual Gaussian law. -/
theorem integrable_exp_diagonalCenteredQuadratic (weights : ι → ℝ) (θ : ℝ)
    (hθ : ∀ i, θ * weights i < 1 / 2) :
    Integrable (fun g => Real.exp (θ * diagonalCenteredQuadratic weights g))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_exp_diagonalCenteredQuadratic weights θ hθ]
  apply (Finset.prod_pos ?_).ne'
  intro i _
  apply div_pos (Real.exp_pos _)
  apply Real.sqrt_pos.mpr
  linarith [hθ i]

/-- Sharp positive diagonal MGF under the actual independent Gaussian coordinates. -/
theorem integral_exp_diagonalCenteredQuadratic_upper (weights : ι → ℝ) (θ M : ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hM : ∀ i, weights i ≤ M) (hθ : 0 ≤ θ)
    (hsmall : 2 * θ * M < 1) :
    (∫ g, Real.exp (θ * diagonalCenteredQuadratic weights g) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      Real.exp (θ ^ 2 * (∑ i, weights i ^ 2) / (1 - 2 * θ * M)) := by
  have hc (i : ι) : θ * weights i < 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (hM i) hθ
    linarith
  have hd : 0 < 1 - 2 * θ * M := by linarith
  rw [integral_exp_diagonalCenteredQuadratic weights θ hc]
  have hscalar (i : ι) : Real.exp (-θ * weights i) / Real.sqrt (1 - 2 * θ * weights i) ≤
      Real.exp (θ ^ 2 * weights i ^ 2 / (1 - 2 * θ * M)) := by
    have h := integral_exp_centered_gaussian_sq_upper (θ * weights i) (mul_nonneg hθ (hw i)) (hc i)
    rw [integral_exp_centered_gaussian_sq (θ * weights i) (hc i)] at h
    have hnum : (θ * weights i) ^ 2 / (1 - 2 * (θ * weights i)) ≤
        θ ^ 2 * weights i ^ 2 / (1 - 2 * θ * M) := by
      rw [mul_pow]
      apply div_le_div_of_nonneg_left (by positivity) hd
      have hh := mul_le_mul_of_nonneg_left (hM i) hθ
      linarith
    simpa only [neg_mul, mul_assoc] using h.trans (Real.exp_le_exp.mpr hnum)
  calc
    _ ≤ ∏ i, Real.exp (θ ^ 2 * weights i ^ 2 / (1 - 2 * θ * M)) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
      · intro i _
        exact hscalar i
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_div, Finset.mul_sum]

/-- Sharp negative diagonal MGF has no smallness restriction. -/
theorem integral_exp_neg_diagonalCenteredQuadratic_upper (weights : ι → ℝ) (θ : ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hθ : 0 ≤ θ) :
    (∫ g, Real.exp (-θ * diagonalCenteredQuadratic weights g) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      Real.exp (θ ^ 2 * ∑ i, weights i ^ 2) := by
  have hc (i : ι) : -θ * weights i < 1 / 2 := by
    have hn := mul_nonneg hθ (hw i)
    nlinarith
  rw [integral_exp_diagonalCenteredQuadratic weights (-θ) hc]
  have hscalar (i : ι) : Real.exp (-(-θ) * weights i) / Real.sqrt (1 - 2 * (-θ) * weights i) ≤
      Real.exp (θ ^ 2 * weights i ^ 2) := by
    have h := integral_exp_neg_centered_gaussian_sq_upper (θ * weights i) (mul_nonneg hθ (hw i))
    rw [integral_exp_centered_gaussian_sq (-(θ * weights i)) (by nlinarith [mul_nonneg hθ (hw i)])] at h
    simpa only [neg_mul, mul_assoc, mul_pow] using h
  calc
    _ ≤ ∏ i, Real.exp (θ ^ 2 * weights i ^ 2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
      · intro i _
        exact hscalar i
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

end SqrtDiffusion.Tests
