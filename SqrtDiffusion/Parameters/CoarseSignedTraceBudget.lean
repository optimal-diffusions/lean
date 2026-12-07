import SqrtDiffusion.Parameters.CoarseTimeJacobianMargins
import SqrtDiffusion.Parameters.CoarseTrajectoryFieldBudget

/-! # Unchanged source margins pay the three remaining real signed-trace budgets

No calibration is added. The product hL=b⁻⁴, squared-step bound and existing
large-b budget absorb each remainder into C₂Q/h.
-/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open Posterior Predictor
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The combined squared-field/cross-term budget is paid by the original hL identity. -/
theorem signedTrace_vector_budget :
    (1+2*lebesgueLog (J-1))*(coarseTrajectoryFieldBound J b L)^2 ≤
      interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  have hC : 0 ≤ interpolationRemainderConstant 2 := le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hb := p.b_pos
  have hJ := p.J_real
  have hj0 : (0:ℝ)≤J := Nat.cast_nonneg _
  have hL := p.tolerance_pos
  have hF : (coarseTrajectoryFieldBound J b L)^2 =
      98304*interpolationRemainderConstant 2*(J:ℝ)^4*(L/b) := by
    unfold coarseTrajectoryFieldBound
    simp only [mul_pow,Real.sq_sqrt (show 0≤6*interpolationRemainderConstant 2 by positivity),
      Real.sq_sqrt (div_nonneg hL.le hb.le)]
    ring
  have hFh : h*(coarseTrajectoryFieldBound J b L)^2 =
      98304*interpolationRemainderConstant 2*(J:ℝ)^4/b^5 := by
    rw [hF]
    calc _ = 98304*interpolationRemainderConstant 2*(J:ℝ)^4*(h*L)/b := by ring
         _ = _ := by rw [p.product]; field_simp
  have hΛ : 1+2*lebesgueLog (J-1)≤7*(J:ℝ) := by
    have := (coarse_lebesgueLog_bounds p.nodes).2
    linarith
  have hK : (43008:ℝ)≤b^2 := (show (43008:ℝ)≤100000000 by norm_num).trans
    (p.frobenius_b_large.trans (le_self_pow₀ p.large.le (by decide : (2:ℕ)≠0)))
  have hj2 := pow_le_pow_left₀ hj0 p.J_le_b 2
  have hpoly : 43008*(J:ℝ)^2≤b^4 := by
    have he := mul_le_mul hK hj2 (sq_nonneg (J:ℝ)) (sq_nonneg b)
    nlinarith
  have hfrac : 43008*(J:ℝ)^2/b^4≤1 := (div_le_one (pow_pos hb 4)).2 hpoly
  apply (le_div_iff₀ p.step_pos).2
  calc
    _ = (1+2*lebesgueLog (J-1))*(h*(coarseTrajectoryFieldBound J b L)^2) := by ring
    _ ≤ (7*(J:ℝ))*(h*(coarseTrajectoryFieldBound J b L)^2) :=
      mul_le_mul_of_nonneg_right hΛ (mul_nonneg p.step_pos.le (sq_nonneg _))
    _ = (interpolationRemainderConstant 2*coarseTrajectoryQ J b)*(43008*(J:ℝ)^2/b^4) := by
      rw [hFh]; unfold coarseTrajectoryQ; field_simp; ring
    _ ≤ (interpolationRemainderConstant 2*coarseTrajectoryQ J b)*1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_nonneg hC p.Q_pos.le)
    _ = _ := mul_one _

/-- Effective covariance trace is paid by the original squared-step intrinsic margin. -/
theorem signedTrace_scalar_covariance_budget :
    2240*h*coarseTrajectoryDbar J b d1 h L Cstar ≤
      interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  have hb := p.b_pos
  have hj0 : (0:ℝ)≤J := Nat.cast_nonneg _
  have hK : (56000:ℝ)≤b^4 := (show (56000:ℝ)≤100000000 by norm_num).trans
    (p.frobenius_b_large.trans (le_self_pow₀ p.large.le (by decide : (4:ℕ)≠0)))
  have hfrac : 56000/b^4≤1 := (div_le_one (pow_pos hb 4)).2 hK
  apply (le_div_iff₀ p.step_pos).2
  calc
    _ = 2240*h^2*coarseTrajectoryDbar J b d1 h L Cstar := by ring
    _ ≤ 2240*h^2*(400*(J:ℝ)^3*d1) :=
      mul_le_mul_of_nonneg_left p.Dbar_le (by positivity)
    _ = (896000*(J:ℝ)^3)*(h^2*d1) := by ring
    _ ≤ (896000*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
    _ = coarseTrajectoryQ J b*(56000/b^4) := by unfold coarseTrajectoryQ; field_simp; ring
    _ ≤ coarseTrajectoryQ J b*1 := mul_le_mul_of_nonneg_left hfrac p.Q_pos.le
    _ ≤ interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
      have he := mul_le_mul_of_nonneg_right one_le_interpolationRemainderConstant_two p.Q_pos.le
      simpa only [mul_one,one_mul] using he

/-- The actual covariance–Jacobian trace budget is paid by the same hL identity. -/
theorem signedTrace_covariance_jacobian_budget :
    6*lebesgueLog (J-1)*h*(7584*L)^2 ≤
      interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  have hb := p.b_pos
  have hj0 : (0:ℝ)≤J := Nat.cast_nonneg _
  have hj1 : (1:ℝ)≤J := le_trans (by norm_num) p.J_real
  have hΛ : lebesgueLog (J-1)≤3*(J:ℝ)^3 :=
    (coarse_lebesgueLog_bounds p.nodes).2.trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hj1 (by decide : (3:ℕ)≠0)) (by norm_num))
  have hK : (64706688:ℝ)≤b^7 := (show (64706688:ℝ)≤100000000 by norm_num).trans
    (p.frobenius_b_large.trans (le_self_pow₀ p.large.le (by decide : (7:ℕ)≠0)))
  have hfrac : 64706688/b^7≤1 := (div_le_one (pow_pos hb 7)).2 hK
  apply (le_div_iff₀ p.step_pos).2
  calc
    _ = (6*lebesgueLog (J-1)*7584^2)*(h*L)^2 := by ring
    _ ≤ (6*(3*(J:ℝ)^3)*7584^2)*(h*L)^2 := by gcongr
    _ = coarseTrajectoryQ J b*(64706688/b^7) := by
      rw [p.product]; unfold coarseTrajectoryQ; field_simp; ring
    _ ≤ coarseTrajectoryQ J b*1 := mul_le_mul_of_nonneg_left hfrac p.Q_pos.le
    _ ≤ interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
      have he := mul_le_mul_of_nonneg_right one_le_interpolationRemainderConstant_two p.Q_pos.le
      simpa only [mul_one,one_mul] using he

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
