import SqrtDiffusion.Posterior.TiltConditioningTailLp
import SqrtDiffusion.Posterior.GaussianUnboundedLikelihood
import SqrtDiffusion.Posterior.GaussianProjectionMoments

/-! # Actual Gaussian moments of the negative-quadratic conditioning weight -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

/-- The actual negative-quadratic anchored likelihood, at amplitude t. -/
def tiltConditioningLikelihoodWeight (t : ℝ) (β g u : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (t ^ 2 * ⟪β, u⟫) * gaussianExponential t g u

theorem tiltConditioningLikelihoodWeight_eq_gaussianExponential (t : ℝ)
    (β g u : EuclideanSpace ℝ ι) :
    tiltConditioningLikelihoodWeight t β g u = gaussianExponential t (t • β + g) u := by
  unfold tiltConditioningLikelihoodWeight gaussianExponential
  rw [← Real.exp_add, inner_add_right, inner_smul_right, real_inner_comm u β]
  congr 1
  ring

theorem tiltConditioningLikelihoodWeight_rpow (t p : ℝ) (β g u : EuclideanSpace ℝ ι) :
    tiltConditioningLikelihoodWeight t β g u ^ p =
      Real.exp (p * (t ^ 2 * ⟪β, u⟫ - t ^ 2 * ‖u‖ ^ 2 / 2)) * Real.exp ((t * p) * ⟪u, g⟫) := by
  unfold tiltConditioningLikelihoodWeight gaussianExponential
  rw [← Real.exp_add, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

theorem integrable_tiltConditioningLikelihoodWeight_rpow (t p : ℝ) (β u : EuclideanSpace ℝ ι) :
    Integrable (fun g => tiltConditioningLikelihoodWeight t β g u ^ p)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  simp_rw [tiltConditioningLikelihoodWeight_rpow]
  exact (integrable_exp_inner_stdGaussian u (t * p)).const_mul _

/-- Gaussian integration keeps the negative quadratic term, producing exactly p(p−1). -/
theorem integral_tiltConditioningLikelihoodWeight_rpow (t p : ℝ) (β u : EuclideanSpace ℝ ι) :
    (∫ g, tiltConditioningLikelihoodWeight t β g u ^ p ∂stdGaussian (EuclideanSpace ℝ ι)) =
      Real.exp (t ^ 2 * p * (p - 1) * ‖u‖ ^ 2 / 2 + t ^ 2 * p * ⟪β, u⟫) := by
  simp_rw [tiltConditioningLikelihoodWeight_rpow]
  rw [integral_const_mul, integral_exp_inner_stdGaussian, ← Real.exp_add]
  congr 1
  ring

/-- The exact Gaussian exponent is absorbed by the supplied statistic with explicit slack. -/
theorem tiltConditioningLikelihoodMoment_exponent_le (t p c : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hsmall : t ^ 2 * p ^ 2 ≤ c / 8)
    (β r u : EuclideanSpace ℝ ι) :
    t ^ 2 * p * (p - 1) * ‖u‖ ^ 2 / 2 + t ^ 2 * p * ⟪β, u⟫ ≤
      c / 4 * eulerTiltStatistic r u + 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c := by
  have hlin := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm β u) (show 0 ≤ t ^ 2 * p by positivity)
  have hin : t ^ 2 * p * ⟪β, u⟫ ≤ t ^ 2 * p * ‖β‖ * ‖u‖ := by
    have h := mul_le_mul_of_nonneg_left (le_abs_self ⟪β, u⟫) (show 0 ≤ t ^ 2 * p by positivity)
    nlinarith
  have hcoef : t ^ 2 * p * (p - 1) / 2 ≤ c / 16 := by
    have ht : 0 ≤ t ^ 2 * p := by positivity
    nlinarith
  have hconst : c * (2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c) = 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 := by field_simp
  have hy : t ^ 2 * p * ‖β‖ * ‖u‖ ≤ c / 8 * ‖u‖ ^ 2 + 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c := by
    apply (mul_le_mul_iff_left₀ hc).mp
    nlinarith [sq_nonneg (c * ‖u‖ / 4 - t ^ 2 * p * ‖β‖)]
  have hnorm : ‖u‖ ^ 2 ≤ eulerTiltStatistic r u := le_add_of_nonneg_right (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_left hnorm (show 0 ≤ c / 4 by positivity)]

end SqrtDiffusion.Posterior
