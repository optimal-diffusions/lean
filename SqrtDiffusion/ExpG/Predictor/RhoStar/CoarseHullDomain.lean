import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

set_option linter.unusedSectionVars false

/-! # The actual fixed-ellipse coarse hull lies in the derived open analytic domain -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (PositiveTrajectoryTested actualHullOpen isOpen_actualHullOpen positiveTrajectory_hull_control)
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

variable (ϑ) in
/-- The open set is derived from genuine posterior integrals and the entire actual coefficient map. -/
def coarseHullAnalyticOpen : Set ℂ :=
  coarseHullCoeff cρ J s h Cstar q ⁻¹'
    actualHullOpen ϑ prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)

theorem isOpen_coarseHullAnalyticOpen {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    IsOpen (coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z d q) :=
  (isOpen_actualHullOpen prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) hexp).preimage
    (differentiable_coarseHullCoeff cρ J s h Cstar q).continuous

/-- The stronger scalar guard controls the actual Euler offset at each ellipse point. -/
theorem coarseHull_point_tilt_small (hJ : J ≠ 0) (hh : 0 < h) (h3 : 3*h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
    (hc : 64 * (34*h^2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / (((2*ϑ/5)) * min 1 L))) ≤ (2*ϑ/5)) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    64 * ‖Predictor.hullEulerOffset s h u‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / (((2*ϑ/5)) * min 1 L))) ≤ (2*ϑ/5) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  obtain ⟨_, _, _, _, _, _, hcu⟩ := hull_coefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  obtain ⟨_, _, _, _, _, _, hus, _⟩ := hullTotalWeight_on_ellipse s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  have hnorm : ‖Predictor.hullEulerOffset s h u‖ ≤ 34*h^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hus hh.le]
  have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
  have hden : ((2*ϑ/5):ℝ) * min 1 L ≤ (2*ϑ/5) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L)
      (by positivity : (0:ℝ)≤(2*ϑ/5))
  have hlog : 0 ≤ Real.log (16 / (((2*ϑ/5)) * min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    (by linarith [hT.one_le_budget])).trans hc

/-- The actual closed filled ellipse is contained in a genuine open nonzero-partition domain. -/
theorem panelEllipse_subset_coarseHullAnalyticOpen (hJ : J ≠ 0) (hh : 0 < h)
    (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar) {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
    (hc : 64 * (34*h^2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / (((2*ϑ/5)) * min 1 L))) ≤ (2*ϑ/5)) :
    panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) ⊆
      coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z d q := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  intro u hu
  obtain ⟨_, hς, _, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have hc' := coarseHull_point_tilt_small cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have hcontrol := positiveTrajectory_hull_control hT hσ hc'
  have hsector := (hull_coefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu).2.2.2.1
  change coarseHullCoeff cρ J s h Cstar q u ∈ actualHullOpen ϑ prior s z _ _
  rw [coarseHullCoeff_eq cρ hς]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    exact (hsector k.1.1 k.1.2 k.2).1
  · change 2 * ∑ k, (hullWeightsAt J s h Cstar (rhoJ cρ J) q u k).re < 1
    linarith [hσ.sum_re_le]
  · exact hT.tilt_norm_lt prior hc'
  · change hullIntegral _ (fun _ => (1:ℂ)) _ _ ≠ 0
    simpa only [hullIntegral, smul_eq_mul, mul_one, partition] using hcontrol.1.2
end SqrtDiffusion.RhoStar.ExpG

