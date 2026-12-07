import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # Actual coarse complex moments, holomorphy and canonical identification -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]

/-- The centered signal moment along the actual natural-parameter hull. -/
def coarseHullCenteredMean (u : ℂ) : EuclideanSpace ℂ ι :=
  normalizedHullIntegral (Channel.posterior prior s z)
    (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
    (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d))
    (coarseHullCoeff cρ J s h Cstar q u)

/-- The centered score field `m_u(Z_u) - exp(u-s) m_s(z)`. -/
def coarseHullField (u : ℂ) : EuclideanSpace ℂ ι :=
  Complex.exp (u-(s:ℂ)) • coarseHullCenteredMean cρ prior J s h Cstar z d q u

/-- The bilinear covariance has the genuine channel scaling. -/
def coarseHullCovariance (u : ℂ) (i j : ι) : ℂ :=
  Complex.exp (u-(s:ℂ)) ^ 2 *
    (normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => ((Channel.posteriorFluctuation prior s z y i *
        Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ))
      (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d))
      (coarseHullCoeff cρ J s h Cstar q u) -
    coarseHullCenteredMean cρ prior J s h Cstar z d q u i *
      coarseHullCenteredMean cρ prior J s h Cstar z d q u j)

/-- Holomorphy is derived on the actual open domain, not supplied by a trajectory premise. -/
theorem differentiableOn_coarseHullCenteredMean {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (coarseHullCenteredMean cρ prior J s h Cstar z d q)
      (coarseHullAnalyticOpen cρ prior J s h Cstar z d q) := by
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
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (coarseHullField cρ prior J s h Cstar z d q)
      (coarseHullAnalyticOpen cρ prior J s h Cstar z d q) :=
  ((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).differentiableOn).smul
    (differentiableOn_coarseHullCenteredMean cρ prior J s h Cstar z d q hexp)

theorem differentiableOn_coarseHullCovariance {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) (i j : ι) :
    DifferentiableOn ℂ (fun u => coarseHullCovariance cρ prior J s h Cstar z d q u i j)
      (coarseHullAnalyticOpen cρ prior J s h Cstar z d q) := by
  have hm : Measurable (fun y => ((Channel.posteriorFluctuation prior s z y i *
      Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ)) := by
    unfold Channel.posteriorFluctuation; fun_prop
  have hsecond := (differentiableOn_actualHullMoment prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) hexp hm.aestronglyMeasurable
    (fun y => norm_fluctuation_product_le_one_add_statistic prior s z y i j)).comp
      (differentiable_coarseHullCoeff cρ J s h Cstar q).differentiableOn
      (fun _ (ha : _ ∈ coarseHullAnalyticOpen cρ prior J s h Cstar z d q) => ha)
  have hmean := differentiableOn_coarseHullCenteredMean cρ prior J s h Cstar z d q hexp
  have hi := (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hmean
  have hj := (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp_differentiableOn hmean
  exact ((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).pow 2).differentiableOn.mul
    (hsecond.sub (hi.mul hj))

/-- Cancellation of the centering constants identifies the actual normalized moments. -/
theorem coarseHullMoment_eq_channelNormalized {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (V : EuclideanSpace ℝ ι → E)
    (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    normalizedHullIntegral (Channel.posterior prior s z) V
      (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d))
      (coarseHullCoeff cρ J s h Cstar q u) =
    eulerTiltNormalizedMoment (Channel.posterior prior s z)
      (Channel.posteriorFluctuation prior s z) (z-Channel.posteriorMean prior s z) V
      (u-(s:ℂ), hullDisplacement J s h q d u) := by
  rw [coarseHullCoeff_eq cρ hς]
  have he := hullLikelihood_hull_eq prior hJ s hh hC (rhoJ_pos cρ J) q u hς z d
  have hi := congrArg (fun H => ∫ y, H y • V y ∂Channel.posterior prior s z) he
  simpa only [hullLikelihood, channelComplexTiltDensity, integral_normalizedDensity_smul,
    normalizedHullIntegral, hullIntegral, partition, smul_eq_mul, mul_one,
    eulerTiltNormalizedMoment, eulerTiltWeightedIntegral, eulerTiltPartitionIntegral,
    channelComplexTiltExponent] using hi

theorem coarseHullCenteredMean_eq_channel (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar)
    (u : ℂ) (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    coarseHullCenteredMean cρ prior J s h Cstar z d q u =
      channelComplexTiltCenteredMean prior s z (u-(s:ℂ), hullDisplacement J s h q d u) :=
  coarseHullMoment_eq_channelNormalized cρ prior J s h Cstar z d q _ hJ hh hC u hς

theorem coarseHullCovariance_eq_channel (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar)
    (u : ℂ) (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    coarseHullCovariance cρ prior J s h Cstar z d q u =
      channelComplexTiltCovariance prior s z (u-(s:ℂ), hullDisplacement J s h q d u) := by
  funext i j
  unfold coarseHullCovariance channelComplexTiltCovariance
  rw [coarseHullCenteredMean_eq_channel cρ prior J s h Cstar z d q hJ hh hC u hς]
  congr 2
  exact coarseHullMoment_eq_channelNormalized cρ prior J s h Cstar z d q _ hJ hh hC u hς
end SqrtDiffusion.RhoStar
