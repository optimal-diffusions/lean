import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain

set_option linter.unusedSectionVars false

/-! # Actual coarse complex moments, holomorphy and canonical identification -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (differentiableOn_actualHullMoment)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]

/-- Holomorphy is derived on the actual open domain, not supplied by a trajectory premise. -/
theorem differentiableOn_coarseHullCenteredMean {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    DifferentiableOn ℂ (coarseHullCenteredMean cρ prior J s h Cstar z d q)
      (coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z d q) := by
  have hm : AEStronglyMeasurable (fun y => realEuclideanComplexification
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable
      (measurable_posteriorFluctuation (prior := prior) s z).aestronglyMeasurable
  exact (differentiableOn_actualHullMoment prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) hexp hm
    (fun y => by simpa only [LinearIsometry.norm_map] using
      norm_fluctuation_le_one_add_statistic prior s z y)).comp
      (differentiable_coarseHullCoeff cρ J s h Cstar q).differentiableOn (fun _ ha => ha)

theorem differentiableOn_coarseHullField {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    DifferentiableOn ℂ (coarseHullField cρ prior J s h Cstar z d q)
      (coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z d q) :=
  ((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).differentiableOn).smul
    (differentiableOn_coarseHullCenteredMean cρ prior J s h Cstar z d q hexp)

theorem differentiableOn_coarseHullCovariance {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) (i j : ι) :
    DifferentiableOn ℂ (fun u => coarseHullCovariance cρ prior J s h Cstar z d q u i j)
      (coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z d q) := by
  have hm : Measurable (fun y => ((Channel.posteriorFluctuation prior s z y i *
      Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ)) := by
    unfold Channel.posteriorFluctuation; fun_prop
  have hsecond := (differentiableOn_actualHullMoment prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) hexp hm.aestronglyMeasurable
    (fun y => norm_fluctuation_product_le_one_add_statistic prior s z y i j)).comp
      (differentiable_coarseHullCoeff cρ J s h Cstar q).differentiableOn
      (fun _ (ha : _ ∈ coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z d q) => ha)
  have hmean := differentiableOn_coarseHullCenteredMean cρ prior J s h Cstar z d q hexp
  have hi := (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hmean
  have hj := (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp_differentiableOn hmean
  exact ((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).pow 2).differentiableOn.mul
    (hsecond.sub (hi.mul hj))

end SqrtDiffusion.RhoStar.ExpG

