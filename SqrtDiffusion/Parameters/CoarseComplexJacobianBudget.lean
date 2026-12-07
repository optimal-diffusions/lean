import SqrtDiffusion.Parameters.CoarseFirstAuxiliaryJacobianBudget

/-! # The original scale pays the all-row complex Jacobian induction constant -/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ}
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem complexJacobian_margin : 10000000*(J:ℝ)*h*L≤1 := by
  have hJ : (J:ℝ)≤b := (by simpa using pow_le_pow_right₀ (by linarith [p.J_real] : (1:ℝ)≤J) (by norm_num : (1:ℕ)≤3) : (J:ℝ)≤(J:ℝ)^3).trans p.J_cube_le_b
  have hb := p.frobenius_b_large
  have hb4 : b^2≤b^4 := pow_le_pow_right₀ p.large.le (by norm_num)
  have he : 10000000*(J:ℝ)*h*L=10000000*(J:ℝ)/b^4 := by
    calc _ = 10000000*(J:ℝ)*(h*L) := by ring
         _ = _ := by rw [p.product]; ring
  rw [he]
  apply (div_le_iff₀ (pow_pos p.b_pos 4)).2
  nlinarith

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
