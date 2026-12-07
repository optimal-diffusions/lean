import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullMoment
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.Predictor.ChebyshevAnalytic

/-! # Genuine fixed-ellipse bounds for the actual coarse posterior field -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable (hJ : J ≠ 0) (hh : 0 < h) (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar)
variable {L D Q δ : ℝ}
variable (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (26/25) z d) L D Q δ)
variable (hc : 64 * (34*h^2) * (positiveTrajectoryBudget L D Q δ +
  Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80)

include hh h3 in
/-- The channel scale is at most two on the complete filled panel ellipse. -/
theorem coarseHull_scale_le_two {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) : ‖Complex.exp (u-(s:ℂ))‖ ≤ 2 := by
  obtain ⟨_, _, _, _, _, _, hus, _⟩ := hullTotalWeight_on_ellipse s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  exact (norm_hullScale_le hh hus).trans ((Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num)))

include hJ hh h3 hC hT hc

/-- Exact v² covariance scaling, now with all integrability and centering hypotheses discharged. -/
theorem coarseHullCovariance_eq_centered {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    coarseHullCovariance prior J s h Cstar z d q u = fun i j =>
      Complex.exp (u-(s:ℂ))^2 * complexCenteredSecondMoment (Channel.posterior prior s z)
        (hullLikelihood prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (26/25) z d)
          (hullWeightsAt J s h Cstar (26/25) q u) (Predictor.hullEulerOffset s h u))
        (Channel.posteriorFluctuation prior s z) i j := by
  obtain ⟨_, hς, _, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
  have hc' := coarseHull_point_tilt_small prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have ha := panelEllipse_subset_coarseHullAnalyticOpen prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  change coarseHullCoeff J s h Cstar q u ∈ actualHullOpen prior s z _ _ at ha
  rw [coarseHullCoeff_eq hς] at ha
  funext i j
  unfold coarseHullCovariance coarseHullCenteredMean
  rw [coarseHullCoeff_eq hς]
  congr 1
  exact positiveTrajectory_covariance_eq prior hT hσ hc' ha.1 i j

/-- Actual covariance continuation, with the manuscript's dimension-free fixed constant. -/
theorem coarseHullCovariance_norm_le {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    complexFrobeniusNorm (coarseHullCovariance prior J s h Cstar z d q u) ≤ 632*L := by
  obtain ⟨_, _, _, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
  have hc' := coarseHull_point_tilt_small prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have hb := (positiveTrajectory_hull_control hT hσ hc').2.2.2.1.1
  have hv := coarseHull_scale_le_two J s h q hh h3 hu
  have hv2 : ‖Complex.exp (u-(s:ℂ))^2‖ ≤ 4 := by rw [norm_pow]; nlinarith [norm_nonneg (Complex.exp (u-(s:ℂ)))]
  rw [coarseHullCovariance_eq_centered prior J s h Cstar z d q hJ hh h3 hC hT hc hu,
    complexFrobeniusNorm_const_mul]
  exact (mul_le_mul hv2 hb (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The scalar epsilon guard gives a uniform bound for the actual field on the entire ellipse. -/
theorem coarseHullField_norm_le
    (heps : 3584 * (34*h^2 * positiveTrajectoryBudget L D Q δ / (1/80))^2 ≤
      32 * interpolationRemainderConstant 2 * Q) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    ‖coarseHullField prior J s h Cstar z d q u‖ ≤
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) := by
  obtain ⟨_, hς, _, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
  have hc' := coarseHull_point_tilt_small prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have ha := panelEllipse_subset_coarseHullAnalyticOpen prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  change coarseHullCoeff J s h Cstar q u ∈ actualHullOpen prior s z _ _ at ha
  rw [coarseHullCoeff_eq hς] at ha
  have hnorm : ‖Predictor.hullEulerOffset s h u‖ ≤ 34*h^2 := by
    obtain ⟨_, _, _, _, _, _, hcu⟩ := hull_coefficients_on_ellipse hJ s hh h3
      (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
    obtain ⟨_, _, _, _, _, _, hus, _⟩ := hullTotalWeight_on_ellipse s hh h3
      (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
    nlinarith [mul_le_mul_of_nonneg_right hus hh.le]
  have hD : 0 ≤ positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  have heps' : 3584 * (‖Predictor.hullEulerOffset s h u‖ * positiveTrajectoryBudget L D Q δ / (1/80))^2 ≤
      32 * interpolationRemainderConstant 2 * Q := by
    refine le_trans ?_ heps
    gcongr
  have hb := positiveTrajectory_mean_norm_sq prior hT hσ hc' ha.1
  have hM := positiveHullL2Budget_le prior hT hσ heps'
  have hb' : ‖coarseHullCenteredMean prior J s h Cstar z d q u‖^2 ≤
      128 * interpolationRemainderConstant 2 * Q * L := by
    unfold coarseHullCenteredMean
    rw [coarseHullCoeff_eq hς]
    exact hb.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM (by norm_num)) hT.scale_pos.le).trans_eq (by ring))
  rw [coarseHullField, norm_smul]
  exact mul_le_mul (coarseHull_scale_le_two J s h q hh h3 hu)
    (Real.le_sqrt_of_sq_le hb') (norm_nonneg _) (by norm_num)

/-- The genuine field satisfies the exact analytic-ellipse input of the existing constant-54 DCT theorem. -/
theorem analyticOnBernsteinEllipse_coarseHullField
    (heps : 3584 * (34*h^2 * positiveTrajectoryBudget L D Q δ / (1/80))^2 ≤
      32 * interpolationRemainderConstant 2 * Q) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L))
      (coarseHullField prior J s h Cstar z d q) := by
  apply AnalyticOnBernsteinEllipse.of_filled_bound (by norm_num : (1:ℝ)≤26/25)
    (isOpen_coarseHullAnalyticOpen prior J s h Cstar z d q hT.exp_start)
    (differentiableOn_coarseHullField prior J s h Cstar z d q hT.exp_start)
  · rw [joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_coarseHullAnalyticOpen prior J s h Cstar z d q hJ hh h3 hC hT hc
  · intro u hu
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact coarseHullField_norm_le prior J s h Cstar z d q hJ hh h3 hC hT hc heps hu
end SqrtDiffusion.Posterior
