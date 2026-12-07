import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The proof-only zero-array Euler family starts the actual prefix induction

The 2J² coincident vertices are counted with multiplicity. They do not represent
additional executed tests. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale PositiveTrajectoryTested)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

variable (ϑ) in
/-- Explicit tested-point hypotheses for the prior array of the actual kth Picard row.
This is an induction conclusion, never an assumed final trajectory oracle. -/
abbrev CoarseTrajectoryPriorFamily (hJ : 2≤J) (s h Cstar b d1 L : ℝ)
    (z : EuclideanSpace ℝ ι) (k : ℕ) : Prop :=
  PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (coarsePriorCoefficient prior hJ s h z k))
    (12*L) (16*d1) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar)

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
include hg

theorem coarseTrajectory_zero_family (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
    (h3 : 3*h≤Real.log 2) (heps : 0<eps) (hepsL : eps≤L) :
    CoarseTrajectoryPriorFamily ϑ cρ prior hJ s h Cstar b d1 L z 0 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hp := coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1 z m hg p h3 heps hepsL
  have hv : Real.exp (3*h)≤2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hL := p.tolerance_pos
  have hd := p.intrinsic
  have he (a : HullIndex J) : hullAuxPoint prior J s h Cstar (rhoJ cρ J) z
      (coarsePriorCoefficient prior hJ s h z 0) a = coarseTrajectoryEuler prior s h z :=
    hullAuxPoint_zero cρ prior s h Cstar z a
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
    simpa only [hullTestedTime, he a] using hp.2.1
  · intro a
    simpa only [hullTestedTime, he a] using hg.exp_euler
  · intro a
    simpa only [hullTestedTime, add_sub_cancel_left] using hv
  · intro a
    change ‖channelPosteriorPairDisplacement prior s (s+3*h) z
      (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (fun _ _ => 0) a)‖ ≤ _
    rw [hullAuxPoint_displacement]
    simpa only [smul_zero, norm_zero] using p.delta_nonneg
  · have hk := hp.2.2.2
    have hb := p.b_pos
    have hs := hullPosteriorKL_sum_le prior J s (s+3*h) (2/b) z
      (fun _ => coarseTrajectoryEuler prior s h z) (by positivity) (fun _ => hk)
    have hs' := hs.trans (ENNReal.ofReal_le_ofReal p.euler_family_budget)
    simpa only [hullTestedTime, he] using hs'
end SqrtDiffusion.RhoStar.ExpG

