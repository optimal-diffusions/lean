import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryFamilySum

/-! # The proof-only zero-array Euler family starts the actual prefix induction

The 2J² coincident vertices are counted with multiplicity. They do not represent
additional executed tests. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Explicit tested-point hypotheses for the prior array of the actual kth Picard row.
This is an induction conclusion, never an assumed final trajectory oracle. -/
abbrev CoarseTrajectoryPriorFamily (hJ : 2≤J) (s h Cstar b d1 L : ℝ)
    (z : EuclideanSpace ℝ ι) (k : ℕ) : Prop :=
  PositiveTrajectoryTested prior s z (hullTestedTime s h)
    (hullAuxPoint prior J s h Cstar (26/25) z (coarsePriorCoefficient prior hJ s h z k))
    (12*L) (16*d1) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar)

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
include hg

theorem coarseTrajectory_zero_family (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (h3 : 3*h≤Real.log 2) (heps : 0<eps) (hepsL : eps≤L) :
    CoarseTrajectoryPriorFamily prior hJ s h Cstar b d1 L (z w) 0 := by
  have hp := coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL
  have hv : Real.exp (3*h)≤2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hL := p.tolerance_pos
  have hd := p.intrinsic
  have he (a : HullIndex J) : hullAuxPoint prior J s h Cstar (26/25) (z w)
      (coarsePriorCoefficient prior hJ s h (z w) 0) a = coarseTrajectoryEuler prior s h (z w) :=
    hullAuxPoint_zero prior s h Cstar (z w) a
  refine { scale_pos := by positivity
           one_le_D := by linarith
           Q_nonneg := p.Q_pos.le
           Q_small := p.Q_le_threshold
           delta_nonneg := p.delta_nonneg
           time_ge := ?_
           cov_start := hp.1
           cov_tested := ?_
           exp_start := hg.2.2.1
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
    simpa only [hullTestedTime, he a] using hg.2.2.2.1
  · intro a
    simpa only [hullTestedTime, add_sub_cancel_left] using hv
  · intro a
    change ‖channelPosteriorPairDisplacement prior s (s+3*h) (z w)
      (hullAuxPoint prior J s h Cstar (26/25) (z w) (fun _ _ => 0) a)‖ ≤ _
    rw [hullAuxPoint_displacement]
    simpa only [smul_zero, norm_zero] using p.delta_nonneg
  · have hk := (klDiv_le_jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h (z w)))).trans hp.2.2.2
    have hb := p.b_pos
    have hs := hullPosteriorKL_sum_le prior J s (s+3*h) (2/b) (z w)
      (fun _ => coarseTrajectoryEuler prior s h (z w)) (by positivity) (fun _ => hk)
    have hs' := hs.trans (ENNReal.ofReal_le_ofReal p.euler_family_budget)
    simpa only [hullTestedTime, he] using hs'
end SqrtDiffusion.Algorithm.Execution
