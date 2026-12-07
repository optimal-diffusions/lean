import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Closing one actual accepted-prefix induction step

The only induction hypothesis is the previous tested family. Analytic continuation,
the sampled coefficient bound and the next displacement are derived from it. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The own accepted observation supplies the mean; its displacement comes from the previous row. -/
theorem coarseTrajectory_slot_kl (k : Fin J) (hk : k.val<m)
    (ih : CoarseTrajectoryPriorFamily ϑ cρ prior hJ s h Cstar b d1 L z k.val)
    (a : HullIndex J) :
    klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a))) ≤
      ENNReal.ofReal (4/b) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1 z m hg p h3 heps hepsL
  have ha := coarseTrajectoryGoodPrefix_aux_certificates cρ prior hJ s h Cstar eps L b d1 z m hg heps hepsL k hk a
  have hd := coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k.val ih k rfl a
  exact (coarseTrajectory_auxiliary_kl_of_kl prior s h L b d1 Cstar z _ p h3 hp.2.2.1 ha.2.2 hp.2.2.2 hd).2.2.2

/-- The next actual tested family is a conclusion, with original-slot KL multiplicity. -/
theorem coarseTrajectory_successor_family (k : Fin J) (hk : k.val<m)
    (ih : CoarseTrajectoryPriorFamily ϑ cρ prior hJ s h Cstar b d1 L z k.val) :
    CoarseTrajectoryPriorFamily ϑ cρ prior hJ s h Cstar b d1 L z (k.val+1) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1 z m hg p h3 heps hepsL
  have hvlo : 1≤Real.exp (3*h) := Real.one_le_exp (by linarith [p.step_pos])
  have hvhi : Real.exp (3*h)≤2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have he (a : HullIndex J) : hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
      (coarsePriorCoefficient prior hJ s h z (k.val+1)) a =
      coarsePotentialPoint cρ hJ prior s h Cstar z (k,a) := by
    rw [coarsePotentialPoint_source, ← coarsePicardCoefficient_eq_potential prior hJ s h z k]
    rfl
  have hL := p.tolerance_pos
  have hd := p.intrinsic
  refine { theta_pos := hθpos
           theta_le := hθle
           scale_pos := by positivity
           one_le_D := by linarith
           Q_nonneg := p.Q_pos.le
           Q_small := p.Q_le_threshold
           delta_nonneg := p.delta_nonneg
           time_ge := ?_
           cov_start := hp.1
           cov_tested := ?_
           exp_start := hg.exp_start
           exp_tested := ?_
           scale := ?_
           disp := ?_
           kl := ?_ }
  · intro a
    change s≤s+3*h
    linarith [p.step_pos]
  · intro a
    have ha := coarseTrajectoryGoodPrefix_aux_certificates cρ prior hJ s h Cstar eps L b d1 z m hg heps hepsL k hk a
    have hc := AuxMomentCert.covariance_source prior s hvlo hvhi ha
    simpa only [hullTestedTime, he a, Real.log_exp] using hc
  · intro a
    simpa only [hullTestedTime, he a] using
      coarseTrajectoryGoodPrefix_aux_moment cρ prior hJ s h Cstar eps L b d1 z m hg k hk a
  · intro a
    simpa only [hullTestedTime, add_sub_cancel_left] using hvhi
  · intro a
    simpa only [hullTestedTime, he a] using
      coarsePotentialPoint_displacement_le cρ prior hJ s h z Cstar b d1 L p h3 hC k.val ih k rfl a
  · have hs := hullPosteriorKL_sum_le prior J s (s+3*h) (4/b) z
      (fun a => coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)) (by have := p.b_pos; positivity)
      (fun a => coarseTrajectory_slot_kl cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL k hk ih a)
    simpa only [hullTestedTime, he] using hs.trans (ENNReal.ofReal_le_ofReal p.latest_family_budget)
end SqrtDiffusion.RhoStar.ExpG

