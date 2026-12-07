import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullReal

/-! # Actual likelihood and uncentered posterior mean on the derived open domain -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Posterior
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)

def coarseHullDensity (u : ℂ) (y : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (hullExponent (coarseHullCoeff J s h Cstar q u)
    (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d)) y) /
  hullIntegral (Channel.posterior prior s z) (fun _ => (1:ℂ))
    (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d))
    (coarseHullCoeff J s h Cstar q u)

def coarseHullMean (u : ℂ) : EuclideanSpace ℂ ι :=
  Complex.exp (u-(s:ℂ)) • (realEuclideanComplexification (Channel.posteriorMean prior s z) +
    coarseHullCenteredMean prior J s h Cstar z d q u)

theorem differentiableOn_coarseHullDensity {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) (y : EuclideanSpace ℝ ι) :
    DifferentiableOn ℂ (fun u => coarseHullDensity prior J s h Cstar z d q u y)
      (coarseHullAnalyticOpen prior J s h Cstar z d q) :=
  (differentiableOn_actualHullDensity prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (26/25) z d) hexp y).comp
    (differentiable_coarseHullCoeff J s h Cstar q).differentiableOn (fun _ hu => hu)

theorem differentiableOn_coarseHullMean {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (coarseHullMean prior J s h Cstar z d q)
      (coarseHullAnalyticOpen prior J s h Cstar z d q) :=
  ((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).differentiableOn).smul
    ((differentiableOn_const _).add (differentiableOn_coarseHullCenteredMean prior J s h Cstar z d q hexp))

theorem coarseHullDensity_eq_channel (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u≠0) :
    coarseHullDensity prior J s h Cstar z d q u =
      channelComplexTiltDensity prior s z (u-(s:ℂ),hullDisplacement J s h q d u) := by
  unfold coarseHullDensity
  rw [coarseHullCoeff_eq hς]
  have he := hullLikelihood_hull_eq prior hJ s hh hC (by norm_num : (0:ℝ)<26/25) q u hς z d
  convert he using 1
  funext y
  simp only [hullLikelihood, normalizedDensity, partition, hullIntegral, smul_eq_mul, mul_one]

theorem coarseHullMean_eq_channel (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u≠0) :
    coarseHullMean prior J s h Cstar z d q u =
      channelComplexTiltMean prior s z (u-(s:ℂ),hullDisplacement J s h q d u) := by
  unfold coarseHullMean channelComplexTiltMean
  rw [coarseHullCenteredMean_eq_channel prior J s h Cstar z d q hJ hh hC u hς]

/-- The partition on the whole filled ellipse is actually nonzero. -/
theorem coarseHullPartition_ne_zero {D Q δ : ℝ} (hJ : J≠0) (hh : 0<h) (h3 : 3*h≤Real.log 2)
    (hC : 32≤Cstar) {Λ : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (26/25) z d) Λ D Q δ)
    (hc : 64*(34*h^2)*(positiveTrajectoryBudget Λ D Q δ+
      Real.log (16/((1/80)*min 1 Λ))) ≤ 1/80)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    hullIntegral (Channel.posterior prior s z) (fun _ => (1:ℂ))
      (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d))
      (coarseHullCoeff J s h Cstar q u) ≠ 0 :=
  (panelEllipse_subset_coarseHullAnalyticOpen prior J s h Cstar z d q hJ hh h3 hC hT hc hu).2
end SqrtDiffusion.Posterior
