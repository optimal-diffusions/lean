import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual canonical Picard rows inherit the derived trajectory certificate -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale PositiveTrajectoryTested)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
variable [RhoStarOK J cρ]

variable (Cstar b d1 L : ℝ) (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar) (k : ℕ)
variable (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (coarsePriorCoefficient prior hJ s h z k))
  (12*L) (16*d1) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar))
include p h3 hC hT

/-- The complex field of the actual kth Picard curve is analytic with the source-sized bound. -/
theorem canonicalCoarsePicard_analytic (q : Fin J) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) (coarseTrajectoryFieldBound J b L)
      (coarseHullField cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  obtain ⟨U, hU, hd, hsub, hbound⟩ := analyticOnBernsteinEllipse_coarseHullField cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z k) q (by omega) p.step_pos h3 hC hT
    p.tilt_guard p.epsilon_sq_guard
  exact ⟨U,hU,hd,hsub,fun u hu => (hbound u hu).trans p.field_bound⟩

/-- Every actual old-array coefficient, including the endpoint modes, has the source bound. -/
theorem coarsePicardCoefficient_bound (q r : Fin J) :
    (rhoJ cρ J)^r.val * ‖coarsePicardCoefficient prior hJ s h z k q r‖ ≤
      54*coarseTrajectoryFieldBound J b L := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  rw [coarsePicardCoefficient_eq_hull_samples prior hJ s h z p.step_pos k q r]
  exact (coarseCoefficient_hull_bound cρ prior hJ s h z Cstar
    (coarsePriorCoefficient prior hJ s h z k) p.step_pos h3 hC hT
    p.tilt_guard p.epsilon_sq_guard q r).trans
      (mul_le_mul_of_nonneg_left p.field_bound (by norm_num))

/-- The pointwise covariance statement concerns the actual posterior on the whole real panel. -/
theorem canonicalCoarsePicard_covariance (q : Fin J) {t : ℝ}
    (ht : t ∈ directCoarsePanel J s h q) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
      (canonicalCoarsePicard prior hJ s h k t z))) ≤ 7584*L := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  have he : (t:ℂ) ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q)) (rhoJ_ge_one cρ J) ht
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q he
  have hbound := coarseHullCovariance_norm_le cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z k) q (by omega) p.step_pos h3 hC hT p.tilt_guard he
  have hreal : coarseHullCovariance cρ prior J s h Cstar z
      (coarsePriorCoefficient prior hJ s h z k) q (t:ℂ) = fun i j =>
      (channelCovarianceMatrix prior t (canonicalCoarsePicard prior hJ s h k t z) i j : ℂ) := by
    funext i j
    rw [coarseHullCovariance_real cρ prior J s h z (coarsePriorCoefficient prior hJ s h z k) q Cstar
      (by omega) p.step_pos (by linarith) t hς,
      ← canonicalCoarsePicard_eq_prior_hull prior hJ s h z p.step_pos k q ht]
  rw [hreal, ← sqrt_frobeniusSq_eq_complexFrobeniusNorm] at hbound
  exact hbound.trans_eq (by ring)
end SqrtDiffusion.RhoStar.ExpG

