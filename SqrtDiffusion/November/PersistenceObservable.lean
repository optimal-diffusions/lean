import SqrtDiffusion.November.OccupationPotentialSmooth
import SqrtDiffusion.Diffusion.ReverseSolutionCut
open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The covariance path on the original absolute clock, extended by the
endpoint state outside the time interval, as in the occupation appendix. -/
def visitCovariance (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D) (hη : 0 ≤ η)
    (hab : a ≤ b) (u : ℝ) (p : E × VectorPath a b ι) : ℝ :=
  sqrt (covarianceEnergy π₀ u (forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab p) u))

end SqrtDiffusion.November
