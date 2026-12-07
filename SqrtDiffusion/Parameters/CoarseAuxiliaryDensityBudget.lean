import SqrtDiffusion.Parameters.CoarseDensityRemainderBudget
import SqrtDiffusion.Parameters.CoarseAuxiliaryCollisionBudget
import SqrtDiffusion.Parameters.CoarseFirstAuxiliaryJacobianBudget

/-! The unchanged source budget pays the actual auxiliary remainder at time 3h.
No real-candidate time theorem is used outside its own interval. -/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open Posterior Predictor
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The factor nine is retained before paying the intrinsic start-trace term. -/
theorem auxiliaryDensity_start_trace_budget :
    (3*h)^2*(80*coarseTrajectoryDbar J b d1 h L Cstar)≤1/16 := by
  have hb := p.b_pos
  have hK : (4608000:ℝ)≤b^4 := (show (4608000:ℝ)≤100000000 by norm_num).trans
    (p.frobenius_b_large.trans (le_self_pow₀ p.large.le (by decide : (4:ℕ)≠0)))
  calc
    _ ≤ (3*h)^2*(80*(400*(J:ℝ)^3*d1)) := by gcongr; exact p.Dbar_le
    _ = (288000*(J:ℝ)^3)*(h^2*d1) := by ring
    _ ≤ (288000*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
    _ ≤ (288000*b)*(1/b^5) := by gcongr; exact p.J_cube_le_b
    _ = 288000/b^4 := by field_simp
    _ ≤ 1/16 := (div_le_iff₀ (pow_pos hb 4)).2 (by linarith)

theorem auxiliaryDensity_covariance_budget : (3*h)^2*(7584*L)^2≤1/16 := by
  have hb := p.frobenius_h_covariance_le_kappa.trans p.frobenius_kappa_le_sixteenth
  have h0 : 0≤h*(7584*L) := by have := p.step_pos; have := p.tolerance_pos; positivity
  have hs := pow_le_pow_left₀ h0 hb 2
  nlinarith

/-- The actual displacement budget is squared before its small-step bound is used. -/
theorem auxiliaryDensity_displacement_budget : (coarseTrajectoryDelta J b h L Cstar)^2≤1/16 := by
  have hd := (div_le_iff₀ p.step_pos).1 p.auxiliary_delta_sq_div_step
  have hb : (8:ℝ)≤b := p.J_cube.trans p.J_cube_le_b
  have hsmall : 1/b^2≤(1/8:ℝ) := (div_le_iff₀ (pow_pos p.b_pos 2)).2 (by nlinarith)
  have hm := mul_le_mul_of_nonneg_right hsmall p.step_pos.le
  nlinarith [p.frobenius_step_le_half]

/-- A stronger intermediate derivative margin follows from the same original scalar budget. -/
theorem auxiliaryDensity_derivative_margin : 1080000*Cstar*h*(J:ℝ)^2*L≤1/4 := by
  have hb := p.frobenius_b_large
  have hscale := p.firstAuxiliary_scale_le_b
  have hb4 : b^2≤b^4 := pow_le_pow_right₀ p.large.le (by norm_num)
  have he : 1080000*Cstar*h*(J:ℝ)^2*L=1080000*(Cstar*(J:ℝ)^2)/b^4 := by
    calc _ = 1080000*(Cstar*(J:ℝ)^2)*(h*L) := by ring
         _ = _ := by rw [p.product]; ring
  rw [he]
  apply (div_le_iff₀ (pow_pos p.b_pos 4)).2
  nlinarith

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
