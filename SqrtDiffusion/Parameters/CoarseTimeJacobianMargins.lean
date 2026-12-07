import SqrtDiffusion.Parameters.CoarseFrobeniusMargins

/-! # Unchanged source margins retain the time-resolved Jacobian factor

The existing κ≤1/16 implies a geometric deviation ≤1/3 and the exact full
Frobenius coefficient ≤10/3. No source constant is increased.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Predictor
namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ}
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The full finite-horizon Jacobian geometric-series deviation is at most one third. -/
theorem timeJacobian_ratio_le_third :
    ((Real.exp h-1)*(7584*L) +
      lebesgueLog (J-1)*h*(7584*L)*(1+Real.exp h)) /
        (1-lebesgueLog (J-1)*h*(7584*L)) ≤ 1/3 := by
  have hk := p.frobenius_kappa_le_sixteenth
  have ht := p.frobenius_h_covariance_le_kappa
  have hM : 0≤7584*L := by have := p.tolerance_pos; positivity
  have hk0 : 0≤lebesgueLog (J-1)*h*(7584*L) :=
    mul_nonneg (mul_nonneg (lebesgueLog_nonneg _) p.step_pos.le) hM
  have he := exp_le_one_add_two_mul p.step_pos.le p.frobenius_step_le_half
  have he2 : Real.exp h≤2 := by linarith [p.frobenius_step_le_half]
  have hfirst : (Real.exp h-1)*(7584*L) ≤ 2*h*(7584*L) := by
    exact mul_le_mul_of_nonneg_right (by linarith) hM
  have hsecond : lebesgueLog (J-1)*h*(7584*L)*(1+Real.exp h) ≤
      3*(lebesgueLog (J-1)*h*(7584*L)) := by nlinarith
  apply (div_le_iff₀ (by linarith : 0<1-lebesgueLog (J-1)*h*(7584*L))).2
  nlinarith

/-- This is exactly the coefficient in the proved full Picard Frobenius estimate. -/
theorem timeJacobian_factor_le_ten_thirds :
    1 + ((Real.exp h-1)*(7584*L) +
      lebesgueLog (J-1)*h*(7584*L)*(1+Real.exp h)) /
        (1-lebesgueLog (J-1)*h*(7584*L)) + Real.exp h ≤ 10/3 := by
  have he := exp_le_one_add_two_mul p.step_pos.le p.frobenius_step_le_half
  linarith [p.timeJacobian_ratio_le_third,p.frobenius_step_le_half]

end CoarseTrajectoryScale
end SqrtDiffusion.Parameters
