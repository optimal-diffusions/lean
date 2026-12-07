import SqrtDiffusion.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Unchanged source margins pay the combined common-center tilt -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Parameters
variable {θ : ℝ}
namespace CoarseTrajectoryScale
variable {θ : ℝ}
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale θ J b d1 h L Cstar)
include p

/-- This uses the pre-existing b^5 time margin and fixed 10^8 J^3 component. -/
theorem two_start_offset_partition_guard :
    64*(34*h^2)*coarseTwoStartOffsetBudget J d1≤(θ/5) := by
  have hpow : b^2≤b^5 := pow_le_pow_right₀ p.large.le (by norm_num)
  have h8 : 8*b≤b^2 := by nlinarith [p.two_start_pairwise_scale]
  have hbig := p.two_start_hull_cubic_budget
  have hj := p.J_cube
  have hbound : (4456448*(J:ℝ)^3)/b^5≤(θ/5) := by
    apply (div_le_iff₀ (pow_pos p.b_pos 5)).2
    have hb8 := p.b_large
    have hJb := p.J_cube_le_b
    have hθ' : 2 / 10000000 ≤ θ / 5 := by
      have := p.theta_lo; unfold thetaLo at this; linarith
    have hb5 : (800000000:ℝ)^4*b ≤ b^5 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 800000000) hb8 4
      calc _ ≤ b^4*b := mul_le_mul_of_nonneg_right this p.b_pos.le
           _ = _ := by ring
    have := mul_le_mul_of_nonneg_right hθ' (pow_nonneg p.b_pos.le 5)
    norm_num at hb5 this ⊢
    nlinarith
  calc _ = (4456448*(J:ℝ)^3)*(h^2*d1) := by unfold coarseTwoStartOffsetBudget;ring
       _ ≤ (4456448*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
       _ = (4456448*(J:ℝ)^3)/b^5 := by ring
       _ ≤ _ := hbound

end CoarseTrajectoryScale
end SqrtDiffusion.RhoJ.ExpG

