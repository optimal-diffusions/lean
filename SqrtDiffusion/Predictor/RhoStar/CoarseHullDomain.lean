import SqrtDiffusion.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Coefficients
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # The actual fixed-ellipse coarse hull lies in the derived open analytic domain -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
open Predictor
variable {ι : Type*} [Fintype ι]

/-- Cancelled entire coefficients, with their literal original auxiliary indices. -/
def coarseHullCoeff (J : ℕ) [RhoStarOK J cρ] (s h Cstar : ℝ) (q : Fin J) (u : ℂ) : Option (HullIndex J) → ℂ
  | none => Predictor.hullEulerOffset s h u
  | some k => directHullWeightEntire J s h Cstar (rhoJ cρ J) q k.1.1 k.1.2 k.2 u

theorem differentiable_coarseHullCoeff (J : ℕ) [RhoStarOK J cρ] (s h Cstar : ℝ) (q : Fin J) :
    Differentiable ℂ (coarseHullCoeff cρ J s h Cstar q) := by
  apply differentiable_pi.mpr
  intro i
  cases i with
  | none =>
    change Differentiable ℂ (Predictor.hullEulerOffset s h)
    unfold Predictor.hullEulerOffset
    exact (((differentiable_hullScale s).sub_const 1).mul
      (differentiable_const _ |>.sub (differentiable_hullScale s))).div_const _
  | some k => exact differentiable_directHullWeightEntire J s h Cstar (rhoJ cρ J) q k.1.1 k.1.2 k.2

theorem coarseHullCoeff_eq {J : ℕ} [RhoStarOK J cρ] {s h Cstar : ℝ} {q : Fin J} {u : ℂ}
    (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    coarseHullCoeff cρ J s h Cstar q u =
      trajCoeff (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) (Predictor.hullEulerOffset s h u) := by
  funext i
  cases i with
  | none => rfl
  | some k => exact (directHullWeight_eq_entire hς).symm

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]

/-- The open set is derived from genuine posterior integrals and the entire actual coefficient map. -/
def coarseHullAnalyticOpen : Set ℂ :=
  coarseHullCoeff cρ J s h Cstar q ⁻¹'
    actualHullOpen prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)

theorem isOpen_coarseHullAnalyticOpen {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    IsOpen (coarseHullAnalyticOpen cρ prior J s h Cstar z d q) :=
  (isOpen_actualHullOpen prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) hexp).preimage
    (differentiable_coarseHullCoeff cρ J s h Cstar q).continuous

/-- The stronger scalar guard controls the actual Euler offset at each ellipse point. -/
theorem coarseHull_point_tilt_small (hJ : J ≠ 0) (hh : 0 < h) (h3 : 3*h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
    (hc : 64 * (34*h^2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    64 * ‖Predictor.hullEulerOffset s h u‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80 := by
  obtain ⟨_, _, _, _, _, _, hcu⟩ := hull_coefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  obtain ⟨_, _, _, _, _, _, hus, _⟩ := hullTotalWeight_on_ellipse s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  have hnorm : ‖Predictor.hullEulerOffset s h u‖ ≤ 34*h^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hus hh.le]
  have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
  have hden : (1/80:ℝ) * min 1 L ≤ 1/80 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L)
      (by norm_num : (0:ℝ) ≤ 1/80)
  have hlog : 0 ≤ Real.log (16 / ((1/80) * min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    (by linarith [hT.one_le_budget])).trans hc

/-- The actual closed filled ellipse is contained in a genuine open nonzero-partition domain. -/
theorem panelEllipse_subset_coarseHullAnalyticOpen (hJ : J ≠ 0) (hh : 0 < h)
    (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar) {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d) L D Q δ)
    (hc : 64 * (34*h^2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80) :
    panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) ⊆
      coarseHullAnalyticOpen cρ prior J s h Cstar z d q := by
  intro u hu
  obtain ⟨_, hς, _, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have hc' := coarseHull_point_tilt_small cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have hcontrol := positiveTrajectory_hull_control hT hσ hc'
  have hsector := (hull_coefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu).2.2.2.1
  change coarseHullCoeff cρ J s h Cstar q u ∈ actualHullOpen prior s z _ _
  rw [coarseHullCoeff_eq cρ hς]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    exact (hsector k.1.1 k.1.2 k.2).1
  · change 2 * ∑ k, (hullWeightsAt J s h Cstar (rhoJ cρ J) q u k).re < 1
    linarith [hσ.sum_re_le]
  · exact hT.tilt_norm_lt prior hc'
  · change hullIntegral _ (fun _ => (1:ℂ)) _ _ ≠ 0
    simpa only [hullIntegral, smul_eq_mul, mul_one, partition] using hcontrol.1.2
end SqrtDiffusion.RhoStar
