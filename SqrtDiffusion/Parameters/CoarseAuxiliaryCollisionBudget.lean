import SqrtDiffusion.Parameters.CoarseInjectivityMargins

/-! # The unchanged source scale pays the actual auxiliary collision budget -/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ}
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem auxiliary_delta_sq_div_step :
    (coarseTrajectoryDelta J b h L Cstar)^2/h≤1/b^2 := by
  have hcoef := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.1
  have hj := p.J_cube_le_b
  have hj0 : 0≤(J:ℝ) := Nat.cast_nonneg _
  have hj5 : (J:ℝ)^5≤b^2 := by
    calc _ ≤ (J:ℝ)^6 := pow_le_pow_right₀ (by linarith [p.J_real]) (by norm_num)
         _ = ((J:ℝ)^3)^2 := by ring
         _ ≤ b^2 := pow_le_pow_left₀ (by positivity) hj 2
  have hprod := mul_le_mul hcoef hj5 (by positivity : (0:ℝ)≤(J:ℝ)^5) p.b_pos.le
  have hnum : coarseTrajectoryA^2*Cstar^2*(J:ℝ)^8≤b^3 := by nlinarith
  have he : (coarseTrajectoryDelta J b h L Cstar)^2/h=
      coarseTrajectoryA^2*Cstar^2*(J:ℝ)^8/b^5 := by
    unfold coarseTrajectoryDelta
    rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (div_nonneg p.tolerance_pos.le p.b_pos.le)]
    have hh := p.step_pos.ne'
    have hb := p.b_pos.ne'
    have hL : L=1/(b^4*h) := by
      apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hb) hh)).2
      have hp := (eq_div_iff (pow_ne_zero 4 hb)).mp p.product
      nlinarith
    rw [hL]
    field_simp
  rw [he]
  calc _ ≤ b^3/b^5 := div_le_div_of_nonneg_right hnum (pow_nonneg p.b_pos.le _)
       _ = 1/b^2 := by field_simp

theorem auxiliary_collision_budget :
    (coarseTrajectoryDelta J b h L Cstar)^2/(Real.exp (3*h)-1)≤1/(3*b^2) := by
  have he : 3*h≤Real.exp (3*h)-1 := by linarith [Real.add_one_le_exp (3*h)]
  calc _ ≤ (coarseTrajectoryDelta J b h L Cstar)^2/(3*h) :=
         div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [p.step_pos]) he
       _ = ((coarseTrajectoryDelta J b h L Cstar)^2/h)/3 := by field_simp
       _ ≤ (1/b^2)/3 := div_le_div_of_nonneg_right p.auxiliary_delta_sq_div_step (by norm_num)
       _ = _ := by ring

theorem auxiliary_collision_small : 1/(3*b^2)≤1/144 := by
  have hb : 8≤b := p.J_cube.trans p.J_cube_le_b
  apply (div_le_iff₀ (by positivity : 0<3*b^2)).2
  nlinarith

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
