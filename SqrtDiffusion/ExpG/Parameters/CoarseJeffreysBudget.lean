import SqrtDiffusion.Parameters.CoarseJeffreysBudget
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

/-! # Original scalar margins give time-resolved real Jeffreys and trace budgets

The constants 5 and 10 are consequences of the existing epsilon-square guard;
no calibration or schedule constant is changed.
-/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
open SqrtDiffusion.Parameters SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {ϑ : ℝ}
open Posterior
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
include p

/-- The actual quadratic centered-tilt remainder is absorbed while retaining τ/h. -/
theorem realJeffreys_time_budget {τ : ℝ} (hτ0 : 0≤τ) (hτ1 : τ≤h) :
    (2/3)*(τ/h)*coarseTrajectoryQ J b +
      1792*(17*τ*h*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5)))^2 ≤
        5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*(τ/h) := by
  let r := τ/h
  let E := 34*h^2*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5))
  have hr0 : 0≤r := div_nonneg hτ0 p.step_pos.le
  have hr1 : r≤1 := (div_le_one p.step_pos).2 hτ1
  have he : 3584*E^2≤32*interpolationRemainderConstant 2*coarseTrajectoryQ J b := p.epsilon_sq_guard
  have hrem : 1792*(17*τ*h*coarseTrajectoryDbar J b d1 h L Cstar/((2*ϑ/5)))^2 = 448*r^2*E^2 := by
    dsimp [r,E]
    field_simp
    ring
  have hrsq : r^2≤r := by nlinarith
  have hcost : 448*r^2*E^2≤4*interpolationRemainderConstant 2*coarseTrajectoryQ J b*r := by
    have hfirst := mul_le_mul_of_nonneg_left hrsq (show 0≤448*E^2 by positivity)
    have hsecond := mul_le_mul_of_nonneg_right he hr0
    nlinarith
  have hC := one_le_interpolationRemainderConstant_two
  have hQ := p.Q_pos.le
  have hlinear : (2/3)*r*coarseTrajectoryQ J b≤ interpolationRemainderConstant 2*coarseTrajectoryQ J b*r := by
    have hcr := mul_le_mul_of_nonneg_right hC (mul_nonneg hQ hr0)
    nlinarith
  rw [hrem]
  change (2/3)*r*coarseTrajectoryQ J b+448*r^2*E^2≤_
  linarith

end SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale

