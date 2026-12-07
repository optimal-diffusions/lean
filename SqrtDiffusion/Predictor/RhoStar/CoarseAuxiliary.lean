import SqrtDiffusion.Algorithm.Execution.CoarsePredictorSemantics
import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore
import SqrtDiffusion.Predictor.DirectOperatorBounds
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Representation
import Mathlib.Logic.Equiv.Fin.Basic
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # Stored DCT-I coefficients and the literal ordered auxiliary points -/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable {J : ℕ} (hJ : 2 ≤ J)
variable [RhoStarOK J cρ]

/-- Scaling is applied exactly once to the actual DCT-I coefficient. -/
def coarseAuxPoint (s h Cstar : ℝ) (z m : E) (values : CoarseArray J ι)
    (k : Posterior.HullIndex J) : E :=
  directEulerCurve s z m (s + 3 * h) +
    (Posterior.hullAuxSign k.2 * (Cstar * h * (J : ℝ) ^ 2 * (rhoJ cρ J) ^ k.1.2.val)) •
      coarseCoefficient hJ values k.1.1 k.1.2

theorem coarseAuxPoint_eq_hull (prior : Measure E) [IsProbabilityMeasure prior]
    (s h Cstar : ℝ) (z : E) (values : CoarseArray J ι) (k : Posterior.HullIndex J) :
    coarseAuxPoint cρ hJ s h Cstar z (Channel.posteriorMean prior s z) values k =
      Posterior.hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (coarseCoefficient hJ values) k := by
  unfold coarseAuxPoint Posterior.hullAuxPoint directEulerCurve
  simp only [add_sub_cancel_left]
  congr 2
  push_cast
  ring

end SqrtDiffusion.RhoStar
