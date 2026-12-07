import SqrtDiffusion.Parameters.CoarseTwoStartHullBudget

/-! # Unchanged source margins pay the combined common-center tilt -/
noncomputable section
namespace SqrtDiffusion.Parameters

def coarseTwoStartOffsetBudget (J : ℕ) (d1 : ℝ) : ℝ := 2048*(J:ℝ)^3*d1

namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem two_start_offset_budget_one : 1≤coarseTwoStartOffsetBudget J d1 := by
  have hjd := mul_le_mul_of_nonneg_right p.J_cube (show 0≤d1 by linarith [p.intrinsic])
  unfold coarseTwoStartOffsetBudget
  nlinarith [p.intrinsic]

theorem two_start_common_budget :
    96*d1+300*L/b+9*(coarseTrajectoryDelta J b h L Cstar)^2+
      (8*(coarseTrajectoryDelta J b h L Cstar)^2+192*L/b)/320≤
      coarseTwoStartOffsetBudget J d1 := by
  have hL : L/b≤d1 := (div_le_iff₀ p.b_pos).2 (by simpa [mul_comm] using p.tolerance_upper)
  have hdelta : (coarseTrajectoryDelta J b h L Cstar)^2≤192*(J:ℝ)^3*d1 := by
    refine p.delta_sq_le.trans ?_
    unfold coarseTrajectoryQ
    calc _ = (192*(J:ℝ)^3)*(L/b) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
  have hjd := mul_le_mul_of_nonneg_right p.J_cube (show 0≤d1 by linarith [p.intrinsic])
  have he : 96*d1+300*L/b+9*(coarseTrajectoryDelta J b h L Cstar)^2+
      (8*(coarseTrajectoryDelta J b h L Cstar)^2+192*L/b)/320=
      96*d1+(1503/5)*(L/b)+(361/40)*(coarseTrajectoryDelta J b h L Cstar)^2 := by ring
  rw [he]
  unfold coarseTwoStartOffsetBudget
  nlinarith

/-- This uses the pre-existing b^5 time margin and fixed 10^8 J^3 component. -/
theorem two_start_offset_partition_guard :
    64*(34*h^2)*coarseTwoStartOffsetBudget J d1≤1/160 := by
  have hpow : b^2≤b^5 := pow_le_pow_right₀ p.large.le (by norm_num)
  have h8 : 8*b≤b^2 := by nlinarith [p.two_start_pairwise_scale]
  have hbig := p.two_start_hull_cubic_budget
  have hj := p.J_cube
  have hbound : (4456448*(J:ℝ)^3)/b^5≤1/160 := by
    apply (div_le_iff₀ (pow_pos p.b_pos 5)).2
    nlinarith
  calc _ = (4456448*(J:ℝ)^3)*(h^2*d1) := by unfold coarseTwoStartOffsetBudget;ring
       _ ≤ (4456448*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
       _ = (4456448*(J:ℝ)^3)/b^5 := by ring
       _ ≤ _ := hbound

theorem two_start_offset_epsilon_guard :
    32*(34*h^2*coarseTwoStartOffsetBudget J d1/(1/160))≤1/2 := by
  have h := p.two_start_offset_partition_guard
  nlinarith

end CoarseTrajectoryScale
end SqrtDiffusion.Parameters
