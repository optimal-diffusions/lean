import SqrtDiffusion.Algorithm.Execution.CoarseReachedRounds
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Algorithm.Execution.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # Seed-free potential Picard points and identification of every reached test -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open ScoreProgram MeasureTheory Predictor
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable [RhoStarOK J cρ]
variable (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)

def coarsePotentialPoint (k : Fin J × Posterior.HullIndex J) : E :=
  coarseAuxPoint cρ hJ s h Cstar z (Channel.posteriorMean prior s z)
    (coarsePotentialValues hJ prior s h z k.1) k.2

theorem coarsePotentialPoint_source (k : Fin J × Posterior.HullIndex J) :
    coarsePotentialPoint cρ hJ prior s h Cstar z k =
      Posterior.hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
        (coarseCoefficient hJ (coarsePotentialValues hJ prior s h z k.1)) k.2 :=
  coarseAuxPoint_eq_hull cρ hJ prior s h Cstar z _ k.2

variable {H : Type v} [MeasurableSpace H]

variable (δ L ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι)
variable (gs : Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

end SqrtDiffusion.RhoStar
