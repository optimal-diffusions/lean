import SqrtDiffusion.Algorithm.Execution.CoarseStartupResidual
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Genuine Euler startup residual for the actual canonical coarse rows

The radius is an explicit quantitative input here. The source constants-only
calibration discharges it later; no startup accuracy is assumed.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.Execution
variable {ϑ : ℝ}
open Posterior Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The startup mean constant `3456/(ϑ √ϑ)` (`ϑ = 1/32` in `Algorithm.Execution.coarseStartupMeanConstant`). -/
def coarseStartupMeanConstant (ϑ : ℝ) : ℝ := 3456/((ϑ:ℝ)*Real.sqrt (ϑ:ℝ))

theorem coarseStartupMeanConstant_pos (hϑ : 0 < ϑ) : 0<coarseStartupMeanConstant ϑ := by
  unfold coarseStartupMeanConstant
  positivity

variable {J : ℕ} (hJ : 2≤J) (s h : ℝ) (x : EuclideanSpace ℝ ι)

end SqrtDiffusion.RhoJ.ExpG

