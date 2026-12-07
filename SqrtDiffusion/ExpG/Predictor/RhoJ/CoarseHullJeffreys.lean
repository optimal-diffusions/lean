import SqrtDiffusion.Predictor.RhoJ.CoarseHullJeffreys
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment

set_option linter.unusedSectionVars false

/-! # Genuine complex-time continuation of the actual centered Jeffreys quantity

The entire canceled coefficient map supplies holomorphy on an actual open
convergence/nonzero domain. Equality of totalized expressions is kept separate
from the genuine integrability certificate on that domain.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoJOK J cρ]

theorem differentiableOn_coarseHullCenteredJeffreys {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    DifferentiableOn ℂ (coarseHullCenteredJeffreys cρ prior J s h Cstar z d q)
      (coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z d q) := by
  apply differentiableOn_radialJeffreys
    (measurable_trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d))
    (isOpen_coarseHullAnalyticOpen cρ prior J s h Cstar z d q hexp)
  · intro i
    exact ((differentiable_apply i).comp (differentiable_coarseHullCoeff cρ J s h Cstar q)).differentiableOn
  · intro u hu
    exact trajectoryCoefficientSlab_hullDomain prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) hexp aestronglyMeasurable_const
      (fun y => by simpa using channelExpMomentStatistic_nonneg (prior := prior) s z y) hu.1
  · intro u hu
    exact hu.2

end SqrtDiffusion.RhoJ.ExpG

