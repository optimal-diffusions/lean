import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryBase

/-! # Closing one actual accepted-prefix induction step

The only induction hypothesis is the previous tested family. Analytic continuation,
the sampled coefficient bound and the next displacement are derived from it. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The own accepted observation supplies the mean; its displacement comes from the previous row. -/
theorem coarseTrajectory_slot_kl (k : Fin J) (hk : k.val<m)
    (ih : CoarseTrajectoryPriorFamily prior hJ s h Cstar b d1 L (z w) k.val)
    (a : HullIndex J) :
    klDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+3*h) (coarsePotentialPoint hJ prior s h Cstar (z w) (k,a))) ≤
      ENNReal.ofReal (4/b) := by
  have hp := coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL
  have ha := coarseTrajectoryGoodPrefix_aux_certificates prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg heps hepsL k hk a
  have hd := coarsePotentialPoint_displacement_le prior hJ s h (z w) Cstar b d1 L p h3 hC k.val ih k rfl a
  exact (coarseTrajectory_auxiliary_kl prior s h L b d1 Cstar (z w) _ p h3 hp.2.2.1 ha.2.2.1 hp.2.2.2 hd).2.2.2

/-- The next actual tested family is a conclusion, with original-slot KL multiplicity. -/
theorem coarseTrajectory_successor_family (k : Fin J) (hk : k.val<m)
    (ih : CoarseTrajectoryPriorFamily prior hJ s h Cstar b d1 L (z w) k.val) :
    CoarseTrajectoryPriorFamily prior hJ s h Cstar b d1 L (z w) (k.val+1) := by
  have hp := coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL
  have hvlo : 1≤Real.exp (3*h) := Real.one_le_exp (by linarith [p.step_pos])
  have hvhi : Real.exp (3*h)≤2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have he (a : HullIndex J) : hullAuxPoint prior J s h Cstar (26/25) (z w)
      (coarsePriorCoefficient prior hJ s h (z w) (k.val+1)) a =
      coarsePotentialPoint hJ prior s h Cstar (z w) (k,a) := by
    rw [coarsePotentialPoint_source, ← coarsePicardCoefficient_eq_potential prior hJ s h (z w) k]
    rfl
  have hL := p.tolerance_pos
  have hd := p.intrinsic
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
    have ha := coarseTrajectoryGoodPrefix_aux_certificates prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg heps hepsL k hk a
    have hc := momentCertificates_covariance_source prior s (Real.exp (3*h)) eps L (z w) _ _ hvlo hvhi ha
    simpa only [hullTestedTime, he a, Real.log_exp] using hc
  · intro a
    simpa only [hullTestedTime, he a] using
      coarseTrajectoryGoodPrefix_aux_moment prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg k hk a
  · intro a
    simpa only [hullTestedTime, add_sub_cancel_left] using hvhi
  · intro a
    simpa only [hullTestedTime, he a] using
      coarsePotentialPoint_displacement_le prior hJ s h (z w) Cstar b d1 L p h3 hC k.val ih k rfl a
  · have hs := hullPosteriorKL_sum_le prior J s (s+3*h) (4/b) (z w)
      (fun a => coarsePotentialPoint hJ prior s h Cstar (z w) (k,a)) (by have := p.b_pos; positivity)
      (fun a => coarseTrajectory_slot_kl prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL k hk ih a)
    simpa only [hullTestedTime, he] using hs.trans (ENNReal.ofReal_le_ofReal p.latest_family_budget)
end SqrtDiffusion.Algorithm.Execution
