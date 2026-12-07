import SqrtDiffusion.Posterior.TrajectoryNeighborhood.WeightedRadialIdentity
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullJeffreys
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # Genuine complex-time continuation of the actual centered Jeffreys quantity

The entire canceled coefficient map supplies holomorphy on an actual open
convergence/nonzero domain. Equality of totalized expressions is kept separate
from the genuine integrability certificate on that domain.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology ENNReal
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]

def coarseHullCenteredJeffreys (u : ℂ) : ℂ :=
  radialJeffreys (Channel.posterior prior s z)
    (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d))
    (coarseHullCoeff cρ J s h Cstar q) u

theorem coarseHullCenteredJeffreys_eq_integral (u : ℂ) :
    coarseHullCenteredJeffreys cρ prior J s h Cstar z d q u =
      ∫ y, normalizedDensity (Channel.posterior prior s z)
        (fun w => Complex.exp (hullExponent (coarseHullCoeff cρ J s h Cstar q u)
          (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)) w)) y *
        hullExponent (coarseHullCoeff cρ J s h Cstar q u)
          (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)) y
        ∂Channel.posterior prior s z := by
  unfold coarseHullCenteredJeffreys radialJeffreys hullExpectation hullIntegral normalizedDensity partition
  simp only [smul_eq_mul, mul_one]
  rw [← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by ring)

/-- Algebraic identification alone makes no convergence assertion. -/
theorem coarseHullCenteredJeffreys_eq_channel (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar)
    (u : ℂ) (hς : Predictor.hullTotalWeight s h u≠0) :
    coarseHullCenteredJeffreys cρ prior J s h Cstar z d q u =
      channelComplexCenteredJeffreys prior s z (u-(s:ℂ),hullDisplacement J s h q d u) := by
  rw [coarseHullCenteredJeffreys_eq_integral, coarseHullCoeff_eq cρ hς]
  have hp := hullExponent_hull_eq_channelCenteredTiltExponent prior hJ s hh hC
    (rhoJ_pos cρ J) q u hς z d
  simp_rw [hp]
  rw [channelCenteredTiltExponent_density]
  rfl

theorem differentiableOn_coarseHullCenteredJeffreys {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (coarseHullCenteredJeffreys cρ prior J s h Cstar z d q)
      (coarseHullAnalyticOpen cρ prior J s h Cstar z d q) := by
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

theorem coarseHullCenteredJeffreys_real (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar)
    (t : ℝ) (hς : Predictor.hullTotalWeight s h (t:ℂ)≠0) :
    SqrtDiffusion.jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ≠ ∞ ∧
    coarseHullCenteredJeffreys cρ prior J s h Cstar z d q (t:ℂ) =
      ((SqrtDiffusion.jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (coarseHullCurve prior J s h z d q t))).toReal : ℂ) := by
  rw [coarseHullCenteredJeffreys_eq_channel cρ prior J s h Cstar z d q hJ hh hC _ hς,
    hullDisplacement_real]
  have hp : ((t:ℂ)-(s:ℂ),realEuclideanComplexification (hullRealDisplacement J s h d q t)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    simp only [channelComplexRealParameter,Complex.ofReal_sub]
  rw [hp]
  simpa only [add_sub_cancel,←coarseHullCurve_eq_channelEulerPoint prior J s h z d q t] using
    channelComplexCenteredJeffreys_real prior s (t-s) z (hullRealDisplacement J s h d q t)

end SqrtDiffusion.RhoStar
