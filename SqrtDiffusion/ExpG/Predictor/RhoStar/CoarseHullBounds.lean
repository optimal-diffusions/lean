import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment

set_option linter.unusedSectionVars false

/-! # Genuine fixed-ellipse bounds for the actual coarse posterior field -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (PositiveTrajectoryTested actualHullOpen positiveHullL2Budget_le positiveTrajectory_covariance_eq positiveTrajectory_hull_control positiveTrajectory_mean_norm_sq)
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
variable (hJ : J ≠ 0) (hh : 0 < h) (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar)
variable {L D Q δ : ℝ}
variable (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
variable (hc : 64 * (34*h^2) * (positiveTrajectoryBudget L D Q δ +
  Real.log (16 / (((2*ϑ/5)) * min 1 L))) ≤ (2*ϑ/5))

include hJ hh h3 hC hT hc

/-- Exact v² covariance scaling, now with all integrability and centering hypotheses discharged. -/
theorem coarseHullCovariance_eq_centered {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    coarseHullCovariance cρ prior J s h Cstar z d q u = fun i j =>
      Complex.exp (u-(s:ℂ))^2 * complexCenteredSecondMoment (Channel.posterior prior s z)
        (hullLikelihood prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)
          (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) (Predictor.hullEulerOffset s h u))
        (Channel.posteriorFluctuation prior s z) i j := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  obtain ⟨_, hς, _, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have hc' := coarseHull_point_tilt_small cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have ha := panelEllipse_subset_coarseHullAnalyticOpen cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  change coarseHullCoeff cρ J s h Cstar q u ∈ actualHullOpen ϑ prior s z _ _ at ha
  rw [coarseHullCoeff_eq cρ hς] at ha
  funext i j
  unfold coarseHullCovariance coarseHullCenteredMean
  rw [coarseHullCoeff_eq cρ hς]
  congr 1
  exact positiveTrajectory_covariance_eq prior hT hσ hc' ha.1 i j

/-- Actual covariance continuation, with the manuscript's dimension-free fixed constant. -/
theorem coarseHullCovariance_norm_le {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    complexFrobeniusNorm (coarseHullCovariance cρ prior J s h Cstar z d q u) ≤ 632*L := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  obtain ⟨_, _, _, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have hc' := coarseHull_point_tilt_small cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have hb := (positiveTrajectory_hull_control hT hσ hc').2.2.2.1.1
  have hv := coarseHull_scale_le_two cρ J s h q hh h3 hu
  have hv2 : ‖Complex.exp (u-(s:ℂ))^2‖ ≤ 4 := by rw [norm_pow]; nlinarith [norm_nonneg (Complex.exp (u-(s:ℂ)))]
  rw [coarseHullCovariance_eq_centered cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu,
    complexFrobeniusNorm_const_mul]
  exact (mul_le_mul hv2 hb (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The scalar epsilon guard gives a uniform bound for the actual field on the entire ellipse. -/
theorem coarseHullField_norm_le
    (heps : 3584 * (34*h^2 * positiveTrajectoryBudget L D Q δ / ((2*ϑ/5)))^2 ≤
      32 * interpolationRemainderConstant 2 * Q) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖coarseHullField cρ prior J s h Cstar z d q u‖ ≤
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  obtain ⟨_, hς, _, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have hc' := coarseHull_point_tilt_small cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have ha := panelEllipse_subset_coarseHullAnalyticOpen cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  change coarseHullCoeff cρ J s h Cstar q u ∈ actualHullOpen ϑ prior s z _ _ at ha
  rw [coarseHullCoeff_eq cρ hς] at ha
  have hnorm : ‖Predictor.hullEulerOffset s h u‖ ≤ 34*h^2 := by
    obtain ⟨_, _, _, _, _, _, hcu⟩ := hull_coefficients_on_ellipse hJ s hh h3
      (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
    obtain ⟨_, _, _, _, _, _, hus, _⟩ := hullTotalWeight_on_ellipse s hh h3
      (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
    nlinarith [mul_le_mul_of_nonneg_right hus hh.le]
  have hD : 0 ≤ positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  have heps' : 3584 * (‖Predictor.hullEulerOffset s h u‖ * positiveTrajectoryBudget L D Q δ / ((2*ϑ/5)))^2 ≤
      32 * interpolationRemainderConstant 2 * Q := by
    refine le_trans ?_ heps
    gcongr
  have hb := positiveTrajectory_mean_norm_sq prior hT hσ hc' ha.1
  have hM := positiveHullL2Budget_le prior hT hσ heps'
  have hb' : ‖coarseHullCenteredMean cρ prior J s h Cstar z d q u‖^2 ≤
      128 * interpolationRemainderConstant 2 * Q * L := by
    unfold coarseHullCenteredMean
    rw [coarseHullCoeff_eq cρ hς]
    exact hb.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM (by norm_num)) hT.scale_pos.le).trans_eq (by ring))
  rw [coarseHullField, norm_smul]
  exact mul_le_mul (coarseHull_scale_le_two cρ J s h q hh h3 hu)
    (Real.le_sqrt_of_sq_le hb') (norm_nonneg _) (by norm_num)

/-- The genuine field satisfies the exact analytic-ellipse input of the existing constant-54 DCT theorem. -/
theorem analyticOnBernsteinEllipse_coarseHullField
    (heps : 3584 * (34*h^2 * positiveTrajectoryBudget L D Q δ / ((2*ϑ/5)))^2 ≤
      32 * interpolationRemainderConstant 2 * Q) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L))
      (coarseHullField cρ prior J s h Cstar z d q) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  apply AnalyticOnBernsteinEllipse.of_filled_bound (rhoJ_ge_one cρ J)
    (isOpen_coarseHullAnalyticOpen cρ prior J s h Cstar z d q hT.exp_start)
    (differentiableOn_coarseHullField cρ prior J s h Cstar z d q hT.exp_start)
  · rw [joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_coarseHullAnalyticOpen cρ prior J s h Cstar z d q hJ hh h3 hC hT hc
  · intro u hu
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact coarseHullField_norm_le cρ prior J s h Cstar z d q hJ hh h3 hC hT hc heps hu
end SqrtDiffusion.RhoStar.ExpG

