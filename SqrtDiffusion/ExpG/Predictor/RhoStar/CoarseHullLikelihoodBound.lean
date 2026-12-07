import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment

set_option linter.unusedSectionVars false

/-! # The actual complex likelihood has the explicit L2 deviation budget -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (PositiveTrajectoryTested positiveHullL2Budget positiveHullL2Budget_le positiveTrajectory_hull_control)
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
  Real.log (16/(((2*ϑ/5))*min 1 L))) ≤ (2*ϑ/5))
include hJ hh h3 hC hT hc

theorem coarseHullDensity_l2 (heps : 3584*(34*h^2*positiveTrajectoryBudget L D Q δ/((2*ϑ/5)))^2 ≤
    32*interpolationRemainderConstant 2*Q) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    MemLp (fun y => coarseHullDensity cρ prior J s h Cstar z d q u y-1) 2 (Channel.posterior prior s z) ∧
    (∫ y, ‖coarseHullDensity cρ prior J s h Cstar z d q u y-1‖^2 ∂Channel.posterior prior s z) ≤
      positiveHullL2Budget ϑ prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)
        (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) (Predictor.hullEulerOffset s h u)
        (positiveTrajectoryBudget L D Q δ) ∧
    positiveHullL2Budget ϑ prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)
        (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) (Predictor.hullEulerOffset s h u)
        (positiveTrajectoryBudget L D Q δ) ≤ 64*interpolationRemainderConstant 2*Q := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  obtain ⟨_, hς, _, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
  have hc' := coarseHull_point_tilt_small cρ prior J s h Cstar z d q hJ hh h3 hC hT hc hu
  have he : coarseHullDensity cρ prior J s h Cstar z d q u =
      hullLikelihood prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z d)
        (hullWeightsAt J s h Cstar (rhoJ cρ J) q u) (Predictor.hullEulerOffset s h u) := by
    rw [coarseHullDensity_eq_channel cρ prior J s h Cstar z d q hJ hh (by linarith) u hς]
    exact (hullLikelihood_hull_eq prior hJ s hh (by linarith) (rhoJ_pos cρ J) q u hς z d).symm
  have hb := (positiveTrajectory_hull_control hT hσ hc').2.1
  have hnorm : ‖Predictor.hullEulerOffset s h u‖≤34*h^2 := by
    obtain ⟨_,_,_,_,_,_,hcu⟩ := hull_coefficients_on_ellipse hJ s hh h3
      (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) hC q hu
    obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3
      (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
    nlinarith [mul_le_mul_of_nonneg_right hus hh.le]
  have hD : 0≤positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  have heps' : 3584*(‖Predictor.hullEulerOffset s h u‖*positiveTrajectoryBudget L D Q δ/((2*ϑ/5)))^2 ≤
      32*interpolationRemainderConstant 2*Q := by
    refine le_trans ?_ heps
    gcongr
  rw [he]
  exact ⟨hb.1,hb.2,positiveHullL2Budget_le prior hT hσ heps'⟩
end SqrtDiffusion.RhoStar.ExpG

