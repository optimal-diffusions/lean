import SqrtDiffusion.CurrentMatching.DDPM.SourceSDE
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The normalized DDPM drift is the source score form z+2 grad log q. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem gradient_log_outputDensity (hp : MemLp id 2 prior) (u : ℝ) (z : E) :
    gradient (fun y => Real.log (outputDensity prior u y)) z=posteriorMean prior u z-z := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_log_outputDensity prior hp u z using 1
  ext v
  rfl

theorem normalized_ddpm_drift_score (hp : MemLp id 2 prior) (u : ℝ) (z : E) :
    (2:ℝ) • posteriorMean prior u z-z=
      z+(2:ℝ) • gradient (fun y => Real.log (outputDensity prior u y)) z := by
  rw [gradient_log_outputDensity prior hp u z]
  module

end SqrtDiffusion.CurrentMatching.DDPM
