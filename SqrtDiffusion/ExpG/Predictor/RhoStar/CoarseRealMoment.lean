import SqrtDiffusion.Predictor.RhoStar.CoarseRealMoment
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.RealHullJeffreys
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreysTime

set_option linter.unusedSectionVars false

/-! # Genuine exponential and first moments under the actual real hull posterior

The complex weighted estimate is transported through the exact positive
normalized real likelihood. Integrability is retained before Jensen is applied.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (PositiveTrajectoryTested positiveTrajectory_hull_control)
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
variable (hJ : J≠0) (hh : 0<h) (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar)
variable {L D Q δ : ℝ}
variable (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
variable (hc : 64*(34*h^2)*(positiveTrajectoryBudget L D Q δ+
  Real.log (16/(((2*ϑ/5))*min 1 L)))≤(2*ϑ/5))
include hJ hh h3 hC hT hc

/-- This is the exponential moment of the actual normalized later posterior law. -/
theorem coarseHullCurve_exp_statistic (t : ℝ) (ht : t∈directCoarsePanel J s h q) :
    Integrable (fun y => Real.exp (((ϑ/5))*channelExpMomentStatistic prior s z y))
      (Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ∧
    (∫ y, Real.exp (((ϑ/5))*channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ≤
      4*Real.exp (positiveTrajectoryBudget L D Q δ) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  have hell : (t:ℂ)∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q)) (rhoJ_ge_one cρ J) ht
  obtain ⟨_,hς,_,hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hell
  have hsmall := coarseHull_point_tilt_small cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hell
  have hden : 0<((2*ϑ/5):ℝ)*min 1 L := mul_pos (by positivity) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : ((2*ϑ/5):ℝ)*min 1 L≤(2*ϑ/5) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L) (by positivity : (0:ℝ)≤(2*ϑ/5))
  have hlog : 0≤Real.log (16/(((2*ϑ/5))*min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have hθ : ((ϑ/5):ℝ)+‖Predictor.hullEulerOffset s h (t:ℂ)‖≤(2*ϑ/5) := by
    have hB := hT.one_le_budget
    nlinarith [norm_nonneg (Predictor.hullEulerOffset s h (t:ℂ))]
  obtain ⟨hi,hb⟩ := (positiveTrajectory_hull_control hT hσ hsmall).2.2.1 ((ϑ/5)) hθ
  have he := hullLikelihood_hull_eq prior hJ s hh (by linarith : 0<Cstar)
    (rhoJ_pos cρ J) q (t:ℂ) hς z d
  have hp : ((t:ℂ)-(s:ℂ),hullDisplacement J s h q d (t:ℂ)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    rw [hullDisplacement_real J s h d q t]
    simp only [channelComplexRealParameter,Complex.ofReal_sub]
  rw [he,hp] at hi hb
  let Δ := hullRealDisplacement J s h d q t
  let w := fun y => (channelComplexTiltDensity prior s z (channelComplexRealParameter (t-s) Δ) y).re
  have hwm : Measurable w := Complex.measurable_re.comp
    (measurable_channelComplexTiltDensity prior s z _)
  have hw0 (y : EuclideanSpace ℝ ι) : 0≤w y := by
    dsimp [w]
    rw [channelComplexTiltDensity_real,Complex.ofReal_re]
    exact div_nonneg (Real.exp_nonneg _) (channelEuler_partition_pos prior s (t-s) z Δ).le
  have hnorm (y : EuclideanSpace ℝ ι) :
      ‖channelComplexTiltDensity prior s z (channelComplexRealParameter (t-s) Δ) y‖=w y := by
    dsimp [w]
    rw [channelComplexTiltDensity_real,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (channelEuler_partition_pos prior s (t-s) z Δ).le)
  dsimp only [Δ] at hnorm
  have hiw : Integrable (fun y => w y • Real.exp (((ϑ/5))*channelExpMomentStatistic prior s z y))
      (Channel.posterior prior s z) := by
    simpa only [hnorm,smul_eq_mul] using hi
  have hlaw : Channel.posterior prior t (coarseHullCurve prior J s h z d q t) =
      positiveWeightMeasure (Channel.posterior prior s z) w := by
    have hl := posterior_channelComplexTiltDensity_real prior s (t-s) z Δ
    dsimp only [Δ] at hl
    rw [show s+(t-s)=t by ring,← coarseHullCurve_eq_channelEulerPoint prior J s h z d q t] at hl
    exact hl
  rw [hlaw]
  refine ⟨integrable_positiveWeightMeasure_of_weighted w _ hwm (Filter.Eventually.of_forall hw0) hiw,?_⟩
  rw [integral_positiveWeightMeasure_eq_weighted w _ hwm (Filter.Eventually.of_forall hw0)]
  simpa only [hnorm,smul_eq_mul] using hb

/-- The first moment is linear in the original budget, with actual integrability. -/
theorem coarseHullCurve_statistic_mean (t : ℝ) (ht : t∈directCoarsePanel J s h q) :
    Integrable (channelExpMomentStatistic prior s z)
      (Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ∧
    (∫ y, channelExpMomentStatistic prior s z y
      ∂Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ≤
      5/ϑ*(positiveTrajectoryBudget L D Q δ+Real.log 4) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  obtain ⟨hi,hb⟩ := coarseHullCurve_exp_statistic cρ prior J s h Cstar z d q hJ hh h3 hC hT hc t ht
  have he : 4*Real.exp (positiveTrajectoryBudget L D Q δ) =
      Real.exp (positiveTrajectoryBudget L D Q δ+Real.log 4) := by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]; ring
  rw [he] at hb
  have hj := integrable_and_integral_le_of_exp_bound
    (measurable_channelExpMomentStatistic s z) (channelExpMomentStatistic_nonneg s z)
    (by positivity : (0:ℝ)<(ϑ/5)) hi hb
  exact ⟨hj.1,by convert hj.2 using 1; field_simp⟩

end SqrtDiffusion.RhoStar.ExpG

