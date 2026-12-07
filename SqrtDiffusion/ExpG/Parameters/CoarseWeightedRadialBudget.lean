import SqrtDiffusion.Parameters.CoarseWeightedRadialBudget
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

/-! # Original coarse-scale margins for the weighted Euler radial disk

These scalar inequalities use the existing constants-only trajectory calibration.
They do not change the source scale or assume a partition or Jeffreys bound.
-/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Posterior
variable {ϑ : ℝ}
end SqrtDiffusion.RhoJ.ExpG
namespace SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
open SqrtDiffusion.Parameters SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
include p

/-- Retain the exact squared-step power before discharging the Euler tilt. -/
theorem weightedEuler_scaled_Dbar_le :
    h^2*b*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5)) ≤ 1000000000*(J:ℝ)^3/b^4 := by
  have hb := p.b_pos
  have hθ := p.theta_pos
  have ht := p.theta'_ge
  have ht0 : 0 < 2*ϑ/5 := lt_of_lt_of_le (by norm_num) ht
  have hinv : 1/(2*ϑ/5) ≤ 2500000 := by
    rw [div_le_iff₀ ht0]; linarith
  calc _ = (h^2*b*(1/(2*ϑ/5)))*coarseTrajectoryDbar J b d1 h L Cstar := by ring
       _ ≤ (h^2*b*2500000)*coarseTrajectoryDbar J b d1 h L Cstar := by
         apply mul_le_mul_of_nonneg_right _ p.Dbar_nonneg
         exact mul_le_mul_of_nonneg_left hinv (by positivity)
       _ ≤ (h^2*b*2500000)*(400*(J:ℝ)^3*d1) :=
         mul_le_mul_of_nonneg_left p.Dbar_le (by positivity)
       _ = (1000000000*b*(J:ℝ)^3)*(h^2*d1) := by ring
       _ ≤ (1000000000*b*(J:ℝ)^3)*(1/b^5) :=
         mul_le_mul_of_nonneg_left p.step_square (by positivity)
       _ = _ := by field_simp

/-- No extra Euler-smallness premise is needed for the weighted radial disk. -/
theorem weightedEuler_Dbar_guard :
    h^2*b*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5)) ≤ 1 := by
  have hb := p.b_pos
  have hb0 := p.weightedEuler_scale_lower
  have hj := p.J_cube_le_b
  apply p.weightedEuler_scaled_Dbar_le.trans
  apply (div_le_iff₀ (pow_pos hb 4)).mpr
  have hb3 : (800000000:ℝ)^3*b ≤ b^4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 800000000) hb0 3
    calc _ ≤ b^3*b := mul_le_mul_of_nonneg_right this hb.le
         _ = _ := by ring
  norm_num at hb3 ⊢
  nlinarith

end SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
