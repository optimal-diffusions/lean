import SqrtDiffusion.Posterior.RealTimeExpMomentRecentering
import SqrtDiffusion.Algorithm.Execution.ExactCoarseTrajectory
import SqrtDiffusion.Algorithm.Execution.CoarseFiniteContraction

/-! # Real-time exponential moment of the final exact coarse candidate

For every real time of every coarse panel, the actual Picard iterate `P_n(t)` (`n` at most the number of
certified rows) satisfies the exponential moment bound `eq:exp-moment` at `(t, P_n(t))`, with a budget
linear in `J^3 d_1`.  The proof recenters the actual hull's common-centre moment
(`coarseHullCurve_exp_statistic`) at the real point, using the displacement of the iterate from the Euler
curve, which is controlled by the proved geometric contraction.  No new hypothesis beyond the earlier-good
prefix is used.
-/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open SqrtDiffusion.Posterior SqrtDiffusion.Algorithm.Execution
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The accumulated Picard displacement `(4/3)` times the first update is at most the auxiliary
displacement budget, because `Cstar ≥ 32` and `J ≥ 2`. -/
theorem contraction_displacement_le_delta (hC : 32 ≤ Cstar) :
    4/3*coarseContractionFirstBound (J := J) h b L ≤ coarseTrajectoryDelta J b h L Cstar := by
  have hh := p.step_pos
  have hJ := p.J_real
  have hF : 0 ≤ coarseTrajectoryFieldBound J b L := by
    unfold coarseTrajectoryFieldBound
    have := p.b_pos
    have := p.tolerance_pos
    positivity
  rw [← coarseTrajectoryDelta_eq_scaled_field J b h L Cstar]
  unfold coarseContractionFirstBound
  have hJF : 0 ≤ (J:ℝ)*h*coarseTrajectoryFieldBound J b L := by positivity
  have hcJ : 576 ≤ 54*Cstar*(J:ℝ) := by nlinarith
  have := mul_le_mul_of_nonneg_left hcJ hJF
  nlinarith

/-- Linear budget for the real-time exponential moment of the iterates. -/
theorem real_moment_budget_le (hC : 32 ≤ Cstar) :
    3*(coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4)+
      (4/3*coarseContractionFirstBound (J := J) h b L)^2 ≤ 1700*(J:ℝ)^3*d1 := by
  have hdel := p.contraction_displacement_le_delta hC
  have hF : 0 ≤ 4/3*coarseContractionFirstBound (J := J) h b L := by
    unfold coarseContractionFirstBound coarseTrajectoryFieldBound
    have := p.step_pos
    have := p.b_pos
    have := p.tolerance_pos
    positivity
  have hsq := pow_le_pow_left₀ hF hdel 2
  have hDb : (coarseTrajectoryDelta J b h L Cstar)^2 ≤ coarseTrajectoryDbar J b d1 h L Cstar := by
    have hd := p.intrinsic
    have hL := p.tolerance_pos
    have hQ := p.Q_pos
    unfold coarseTrajectoryDbar positiveTrajectoryBudget
    nlinarith [mul_pos hQ hL]
  have hDle := p.Dbar_le
  have hlog : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hj := p.J_cube
  have hd := p.intrinsic
  have hjd : 8 ≤ (J:ℝ)^3*d1 := by nlinarith
  nlinarith

end SqrtDiffusion.Parameters.CoarseTrajectoryScale

open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters

section Generic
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

/-- The scale `e^{t-s}` is at most two on the whole coarse interval. -/
theorem coarse_scale_le_two {t : ℝ} (ht : t ≤ s+h) (hh : 0<h) (h3 : 3*h≤Real.log 2) :
    Real.exp (t-s) ≤ 2 := by
  calc Real.exp (t-s) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

include hg p h3 hC heps hepsL in
/-- Whole-iterate displacement from the Euler curve is at most the auxiliary displacement budget. -/
theorem coarseTrajectory_prefix_euler_displacement (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    ‖canonicalCoarsePicard prior hJ s h n t (z w) - eulerMap prior s (t-s) (z w)‖ ≤
      4/3*coarseContractionFirstBound (J := J) h b L := by
  have hnn : 0 ≤ coarseContractionFirstBound (J := J) h b L := by
    unfold coarseContractionFirstBound coarseTrajectoryFieldBound
    have := p.step_pos
    positivity
  have key : ∀ k : ℕ, k≤m → ‖canonicalCoarsePicard prior hJ s h k t (z w) -
      eulerMap prior s (t-s) (z w)‖ ≤ 4/3*(1-(1/4:ℝ)^k)*coarseContractionFirstBound (J := J) h b L := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [canonicalCoarsePicard_zero]
      simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := coarseTrajectory_prefix_contraction_real prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
        hg p h3 hC heps hepsL hm k (by omega) q ht
      have hsplit : canonicalCoarsePicard prior hJ s h (k+1) t (z w) - eulerMap prior s (t-s) (z w) =
          (canonicalCoarsePicard prior hJ s h (k+1) t (z w) - canonicalCoarsePicard prior hJ s h k t (z w)) +
          (canonicalCoarsePicard prior hJ s h k t (z w) - eulerMap prior s (t-s) (z w)) := by abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      calc _ ≤ (1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L +
            4/3*(1-(1/4:ℝ)^k)*coarseContractionFirstBound (J := J) h b L := add_le_add h2 h1
        _ = _ := by rw [pow_succ]; ring
  refine (key n hn).trans ?_
  have : 0 ≤ (1/4:ℝ)^n := by positivity
  nlinarith

include hg p h3 hC heps hepsL in
/-- The actual real iterate has the exponential moment bound `eq:exp-moment` at every point of every
panel, derived from the starting-point common-centre moment of the actual hull by real-time
recentering. -/
theorem coarseTrajectory_prefix_real_moment (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J) {t : ℝ}
    (ht : t∈directCoarsePanel J s h q) :
    PosteriorExpMoment prior t (canonicalCoarsePicard prior hJ s h n t (z w)) (1/1920)
      (3*(coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4)+
        (4/3*coarseContractionFirstBound (J := J) h b L)^2) := by
  have hfam := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC
    heps hepsL hm n hn
  have hh := p.step_pos
  have hJ0 : J ≠ 0 := by omega
  have hcurve := canonicalCoarsePicard_eq_prior_hull prior hJ s h (z w) hh n q ht
  obtain ⟨hi, hb⟩ := coarseHullCurve_exp_statistic prior J s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) n) q hJ0 hh h3 hC hfam p.tilt_guard t ht
  rw [← hcurve] at hi hb
  have hDb := p.Dbar_nonneg
  have hK : 4*Real.exp (positiveTrajectoryBudget (12*L) (16*d1) (coarseTrajectoryQ J b)
      (coarseTrajectoryDelta J b h L Cstar)) =
      Real.exp (coarseTrajectoryDbar J b d1 h L Cstar+Real.log 4) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    unfold coarseTrajectoryDbar
    ring
  rw [hK] at hb
  have hpan := directCoarsePanel_subset_Icc hJ s hh q ht
  have hdisp := coarseTrajectory_prefix_euler_displacement prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm n hn q ht
  have hdisp' : ‖channelPosteriorPairDisplacement prior s t (z w)
      (canonicalCoarsePicard prior hJ s h n t (z w))‖ ≤ 4/3*coarseContractionFirstBound (J := J) h b L := by
    refine le_of_eq_of_le ?_ hdisp
    unfold channelPosteriorPairDisplacement
    rw [eulerMap]
    congr 1
    abel
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hmom := posteriorExpMoment_of_common_centre prior s t (z w)
    (canonicalCoarsePicard prior hJ s h n t (z w)) (c₀ := 1/160) (by norm_num) (by norm_num)
    (by linarith) hpan.1 (coarse_scale_le_two s h hpan.2 hh h3) hdisp' hi hb
  norm_num only [show (1/160:ℝ)/12 = 1/1920 by norm_num] at hmom
  exact hmom

end Generic

section Exact
variable {c : Constants} {data : ProblemData} {H : Type*}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J →
  EuclideanSpace ℝ (Fin data.d))
variable (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC)

include hcal hC hlo hhi in
/-- **Real-time exponential moment of the exact coarse iterates.** For every certified row count `n ≤ m ≤ J`,
every panel and every real time in it, `eq:exp-moment` holds at `(t, P_n(t))` with exponent `1/1920` and
budget `1700 J^3 d_1`. The only hypothesis is the earlier-good prefix. -/
theorem exactCoarseTrajectory_real_moment (m : ℕ) (w : H)
    (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs m w)
    (hm : m≤p.common.J) (n : ℕ) (hn : n≤m) (q : Fin p.common.J) {t : ℝ}
    (ht : t∈directCoarsePanel p.common.J s h q) :
    PosteriorExpMoment prior t (canonicalCoarsePicard prior p.common.two_le_J s h n t (z w))
      (1/1920) (1700*(p.common.J:ℝ)^3*p.common.d1) := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  exact (coarseTrajectory_prefix_real_moment prior p.common.two_le_J s h Cstar _ _ _ _ z g0 g1 gs w m
    hg hp h3 hC heps hepsL hm n hn q ht).mono_budget (hp.real_moment_budget_le hC)

end Exact

end SqrtDiffusion.Algorithm.Execution
