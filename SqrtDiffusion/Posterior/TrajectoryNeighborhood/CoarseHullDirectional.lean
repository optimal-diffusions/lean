import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullBounds
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullDirectionalMean

/-! # Actual covariance-sensitive scalar bounds on each coarse panel ellipse -/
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
include hJ hh h3 hC hT hc

/-- The filled ellipse preserves each starting covariance quadratic, including zero. -/
theorem coarseHullField_directional_sq_le
    (heps : 3584*(34*h^2*positiveTrajectoryBudget L D Q δ/(1/80))^2 ≤
      32*interpolationRemainderConstant 2*Q) (e : EuclideanSpace ℝ ι) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    ‖complexDirectionalProjection e (coarseHullField prior J s h Cstar z d q u)‖^2 ≤
      512*interpolationRemainderConstant 2*Q*⟪e,Channel.posteriorCovariance prior s z e⟫ := by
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
  have hb := positiveTrajectory_directional_mean_sq_le prior hT hσ hc' ha.1 heps' e
  have hb' : ‖complexDirectionalProjection e (coarseHullCenteredMean prior J s h Cstar z d q u)‖^2 ≤
      128*interpolationRemainderConstant 2*Q*⟪e,Channel.posteriorCovariance prior s z e⟫ := by
    unfold coarseHullCenteredMean
    rw [coarseHullCoeff_eq hς]
    exact hb
  have hv := coarseHull_scale_le_two J s h q hh h3 hu
  have hv2 : ‖Complex.exp (u-(s:ℂ))‖^2 ≤ 4 := by
    nlinarith only [hv,norm_nonneg (Complex.exp (u-(s:ℂ)))]
  calc
    _ = ‖Complex.exp (u-(s:ℂ))‖^2 *
        ‖complexDirectionalProjection e (coarseHullCenteredMean prior J s h Cstar z d q u)‖^2 := by
      rw [coarseHullField,map_smul,norm_smul,mul_pow]
    _ ≤ 4*(128*interpolationRemainderConstant 2*Q*⟪e,Channel.posteriorCovariance prior s z e⟫) :=
      mul_le_mul hv2 hb' (sq_nonneg _) (by norm_num)
    _ = _ := by ring

/-- A genuine complex-linear projection supplies the scalar analytic DCT contract. -/
theorem analyticOnBernsteinEllipse_coarseHullDirectional
    (heps : 3584*(34*h^2*positiveTrajectoryBudget L D Q δ/(1/80))^2 ≤
      32*interpolationRemainderConstant 2*Q) (e : EuclideanSpace ℝ ι) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)
      (Real.sqrt (512*interpolationRemainderConstant 2*Q*⟪e,Channel.posteriorCovariance prior s z e⟫))
      (fun u => complexDirectionalProjection e (coarseHullField prior J s h Cstar z d q u)) := by
  apply AnalyticOnBernsteinEllipse.of_filled_bound (by norm_num : (1:ℝ)≤26/25)
    (isOpen_coarseHullAnalyticOpen prior J s h Cstar z d q hT.exp_start)
    ((complexDirectionalProjection e).differentiable.comp_differentiableOn
      (differentiableOn_coarseHullField prior J s h Cstar z d q hT.exp_start))
  · rw [joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_coarseHullAnalyticOpen prior J s h Cstar z d q hJ hh h3 hC hT hc
  · intro u hu
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact Real.le_sqrt_of_sq_le
      (coarseHullField_directional_sq_le prior J s h Cstar z d q hJ hh h3 hC hT hc heps e hu)

end SqrtDiffusion.Posterior
