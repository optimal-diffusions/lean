import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # Actual likelihood and uncentered posterior mean on the derived open domain -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]

def coarseHullDensity (u : ℂ) (y : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (hullExponent (coarseHullCoeff cρ J s h Cstar q u)
    (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)) y) /
  hullIntegral (Channel.posterior prior s z) (fun _ => (1:ℂ))
    (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d))
    (coarseHullCoeff cρ J s h Cstar q u)

def coarseHullMean (u : ℂ) : EuclideanSpace ℂ ι :=
  Complex.exp (u-(s:ℂ)) • (realEuclideanComplexification (Channel.posteriorMean prior s z) +
    coarseHullCenteredMean cρ prior J s h Cstar z d q u)

theorem coarseHullDensity_eq_channel (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u≠0) :
    coarseHullDensity cρ prior J s h Cstar z d q u =
      channelComplexTiltDensity prior s z (u-(s:ℂ),hullDisplacement J s h q d u) := by
  unfold coarseHullDensity
  rw [coarseHullCoeff_eq cρ hς]
  have he := hullLikelihood_hull_eq prior hJ s hh hC (rhoJ_pos cρ J) q u hς z d
  convert he using 1
  funext y
  simp only [hullLikelihood, normalizedDensity, partition, hullIntegral, smul_eq_mul, mul_one]

theorem coarseHullMean_eq_channel (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u≠0) :
    coarseHullMean cρ prior J s h Cstar z d q u =
      channelComplexTiltMean prior s z (u-(s:ℂ),hullDisplacement J s h q d u) := by
  unfold coarseHullMean channelComplexTiltMean
  rw [coarseHullCenteredMean_eq_channel cρ prior J s h Cstar z d q hJ hh hC u hς]

end SqrtDiffusion.RhoStar
