import SqrtDiffusion.Parameters.CoarseFrobeniusMargins

/-! # First auxiliary derivative constants paid by the unchanged source scale -/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior
namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ}
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The actual Euler complex Jacobian correction costs at most one in Frobenius norm. -/
theorem firstAuxiliary_hL_guard : 36*h*L≤1 := by
  have hs := p.frobenius_h_covariance_le_kappa.trans p.frobenius_kappa_le_sixteenth
  nlinarith

/-- The original budget already dominates the single auxiliary coefficient scale. -/
theorem firstAuxiliary_scale_le_b : Cstar*(J:ℝ)^2≤b := by
  have ha : 1≤coarseTrajectoryA := by
    have hc := one_le_interpolationRemainderConstant_two
    have hsq := Real.sq_sqrt (show 0≤6*interpolationRemainderConstant 2 by positivity)
    have hn := Real.sqrt_nonneg (6*interpolationRemainderConstant 2)
    unfold coarseTrajectoryA
    nlinarith
  have hs := Real.sqrt_nonneg (3:ℝ)
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hm := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.1
  have hJ := p.J_real
  have hC := p.auxiliary_nonneg
  have hpow : (J:ℝ)^2≤(J:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hcoef : Cstar≤3*Real.sqrt 3*coarseTrajectoryA*Cstar := by
    have hh : 1≤3*Real.sqrt 3*coarseTrajectoryA := by nlinarith
    nlinarith
  calc _ ≤ (3*Real.sqrt 3*coarseTrajectoryA*Cstar)*(J:ℝ)^3 :=
         mul_le_mul hcoef hpow (sq_nonneg _) (by positivity)
       _ ≤ b := hm

/-- Constant54 times the actual analytic 20000L derivative bound fits the original guard. -/
theorem firstAuxiliary_derivative_margin : 1080000*Cstar*h*(J:ℝ)^2*L≤1/2 := by
  have hb := p.frobenius_b_large
  have hscale := p.firstAuxiliary_scale_le_b
  have hb4 : b^2≤b^4 := pow_le_pow_right₀ p.large.le (by norm_num)
  have he : 1080000*Cstar*h*(J:ℝ)^2*L=1080000*(Cstar*(J:ℝ)^2)/b^4 := by
    calc _ = 1080000*(Cstar*(J:ℝ)^2)*(h*L) := by ring
         _ = _ := by rw [p.product]; ring
  rw [he]
  apply (div_le_iff₀ (pow_pos p.b_pos 4)).2
  nlinarith

end CoarseTrajectoryScale
end SqrtDiffusion.Parameters
