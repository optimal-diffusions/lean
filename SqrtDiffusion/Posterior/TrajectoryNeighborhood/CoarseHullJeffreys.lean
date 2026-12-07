import SqrtDiffusion.Posterior.TrajectoryNeighborhood.WeightedRadialIdentity
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullDomain
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullReal

/-! # Genuine complex-time continuation of the actual centered Jeffreys quantity

The entire canceled coefficient map supplies holomorphy on an actual open
convergence/nonzero domain. Equality of totalized expressions is kept separate
from the genuine integrability certificate on that domain.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)

def coarseHullCenteredJeffreys (u : ℂ) : ℂ :=
  radialJeffreys (Channel.posterior prior s z)
    (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d))
    (coarseHullCoeff J s h Cstar q) u

theorem coarseHullCenteredJeffreys_eq_integral (u : ℂ) :
    coarseHullCenteredJeffreys prior J s h Cstar z d q u =
      ∫ y, normalizedDensity (Channel.posterior prior s z)
        (fun w => Complex.exp (hullExponent (coarseHullCoeff J s h Cstar q u)
          (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d)) w)) y *
        hullExponent (coarseHullCoeff J s h Cstar q u)
          (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d)) y
        ∂Channel.posterior prior s z := by
  unfold coarseHullCenteredJeffreys radialJeffreys hullExpectation hullIntegral normalizedDensity partition
  simp only [smul_eq_mul, mul_one]
  rw [← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by ring)

/-- Algebraic identification alone makes no convergence assertion. -/
theorem coarseHullCenteredJeffreys_eq_channel (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar)
    (u : ℂ) (hς : Predictor.hullTotalWeight s h u≠0) :
    coarseHullCenteredJeffreys prior J s h Cstar z d q u =
      channelComplexCenteredJeffreys prior s z (u-(s:ℂ),hullDisplacement J s h q d u) := by
  rw [coarseHullCenteredJeffreys_eq_integral, coarseHullCoeff_eq hς]
  have hp := hullExponent_hull_eq_channelCenteredTiltExponent prior hJ s hh hC
    (by norm_num : (0:ℝ)<26/25) q u hς z d
  simp_rw [hp]
  rw [channelCenteredTiltExponent_density]
  rfl

theorem integrable_coarseHullCenteredJeffreys {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) {u : ℂ}
    (hu : u∈coarseHullAnalyticOpen prior J s h Cstar z d q) :
    Integrable (fun y => normalizedDensity (Channel.posterior prior s z)
      (fun w => Complex.exp (hullExponent (coarseHullCoeff J s h Cstar q u)
        (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d)) w)) y *
      hullExponent (coarseHullCoeff J s h Cstar q u)
        (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d)) y)
      (Channel.posterior prior s z) := by
  have hd := trajectoryCoefficientSlab_hullDomain prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (26/25) z d) hexp (V := fun _ => (1:ℂ)) aestronglyMeasurable_const
    (fun y => by simpa using channelExpMomentStatistic_nonneg (prior := prior) s z y) hu.1
  have hi := integrable_hull_path_deriv (V := fun _ => (1:ℂ)) aestronglyMeasurable_const
    (measurable_trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d))
    hd (coarseHullCoeff J s h Cstar q u)
  simp only [smul_eq_mul,mul_one] at hi
  apply (hi.div_const _).congr
  exact Filter.Eventually.of_forall (fun y => by
    unfold normalizedDensity partition
    ring)

theorem differentiableOn_coarseHullCenteredJeffreys {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (coarseHullCenteredJeffreys prior J s h Cstar z d q)
      (coarseHullAnalyticOpen prior J s h Cstar z d q) := by
  apply differentiableOn_radialJeffreys
    (measurable_trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d))
    (isOpen_coarseHullAnalyticOpen prior J s h Cstar z d q hexp)
  · intro i
    exact ((differentiable_apply i).comp (differentiable_coarseHullCoeff J s h Cstar q)).differentiableOn
  · intro u hu
    exact trajectoryCoefficientSlab_hullDomain prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (26/25) z d) hexp aestronglyMeasurable_const
      (fun y => by simpa using channelExpMomentStatistic_nonneg (prior := prior) s z y) hu.1
  · intro u hu
    exact hu.2

theorem analyticOnNhd_coarseHullCenteredJeffreys {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    AnalyticOnNhd ℂ (coarseHullCenteredJeffreys prior J s h Cstar z d q)
      (coarseHullAnalyticOpen prior J s h Cstar z d q) :=
  (differentiableOn_coarseHullCenteredJeffreys prior J s h Cstar z d q hexp).analyticOnNhd
    (isOpen_coarseHullAnalyticOpen prior J s h Cstar z d q hexp)

def coarseHullJeffreysOpen : Set ℂ :=
  coarseHullAnalyticOpen prior J s h Cstar z d q ∩ {u | Predictor.hullTotalWeight s h u≠0}

theorem isOpen_coarseHullJeffreysOpen {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    IsOpen (coarseHullJeffreysOpen prior J s h Cstar z d q) :=
  (isOpen_coarseHullAnalyticOpen prior J s h Cstar z d q hexp).inter
    ((Predictor.differentiable_hullTotalWeight s h).continuous.isOpen_preimage {0}ᶜ
      isClosed_singleton.isOpen_compl)

theorem integrable_channelCenteredJeffreys_on_coarseHull (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar)
    {D : ℝ} (hexp : PosteriorExpMoment prior s z (1/32) D) {u : ℂ}
    (hu : u∈coarseHullJeffreysOpen prior J s h Cstar z d q) :
    Integrable (fun y => channelComplexTiltDensity prior s z (u-(s:ℂ),hullDisplacement J s h q d u) y *
      channelCenteredTiltExponent prior s z (u-(s:ℂ),hullDisplacement J s h q d u) y)
      (Channel.posterior prior s z) := by
  have hi := integrable_coarseHullCenteredJeffreys prior J s h Cstar z d q hexp hu.1
  rw [coarseHullCoeff_eq hu.2] at hi
  have hp := hullExponent_hull_eq_channelCenteredTiltExponent prior hJ s hh hC
    (by norm_num : (0:ℝ)<26/25) q u hu.2 z d
  simpa only [hp,channelCenteredTiltExponent_density] using hi

theorem analyticOnNhd_channelCenteredJeffreys_on_coarseHull
    (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar) {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    AnalyticOnNhd ℂ (fun u => channelComplexCenteredJeffreys prior s z
      (u-(s:ℂ),hullDisplacement J s h q d u))
      (coarseHullJeffreysOpen prior J s h Cstar z d q) := by
  have hd := (differentiableOn_coarseHullCenteredJeffreys prior J s h Cstar z d q hexp).mono
    (show coarseHullJeffreysOpen prior J s h Cstar z d q ⊆ coarseHullAnalyticOpen prior J s h Cstar z d q from
      fun _ hu => hu.1)
  have hc := hd.congr (fun u hu =>
    (coarseHullCenteredJeffreys_eq_channel prior J s h Cstar z d q hJ hh hC u hu.2).symm)
  exact hc.analyticOnNhd (isOpen_coarseHullJeffreysOpen prior J s h Cstar z d q hexp)

theorem panelEllipse_subset_coarseHullJeffreysOpen (hJ : J≠0) (hh : 0<h)
    (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (26/25) z d) L D Q δ)
    (hc : 64*(34*h^2)*(positiveTrajectoryBudget L D Q δ +
      Real.log (16/((1/80)*min 1 L)))≤1/80) :
    Predictor.panelEllipse (Predictor.directCoarseEndpoint J s h q.castSucc)
      (Predictor.directCoarseEndpoint J s h q.succ) (26/25) ⊆
      coarseHullJeffreysOpen prior J s h Cstar z d q := by
  intro u hu
  exact ⟨panelEllipse_subset_coarseHullAnalyticOpen prior J s h Cstar z d q hJ hh h3 hC hT hc hu,
    Predictor.hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
      (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu⟩

theorem coarseHullCenteredJeffreys_real (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar)
    (t : ℝ) (hς : Predictor.hullTotalWeight s h (t:ℂ)≠0) :
    SqrtDiffusion.jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ≠ ∞ ∧
    coarseHullCenteredJeffreys prior J s h Cstar z d q (t:ℂ) =
      ((SqrtDiffusion.jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (coarseHullCurve prior J s h z d q t))).toReal : ℂ) := by
  rw [coarseHullCenteredJeffreys_eq_channel prior J s h Cstar z d q hJ hh hC _ hς,
    hullDisplacement_real]
  have hp : ((t:ℂ)-(s:ℂ),realEuclideanComplexification (hullRealDisplacement J s h d q t)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    simp only [channelComplexRealParameter,Complex.ofReal_sub]
  rw [hp]
  simpa only [add_sub_cancel,←coarseHullCurve_eq_channelEulerPoint prior J s h z d q t] using
    channelComplexCenteredJeffreys_real prior s (t-s) z (hullRealDisplacement J s h d q t)

end SqrtDiffusion.Posterior
