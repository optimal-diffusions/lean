import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.DirectOperatorBounds

/-! # Actual coarse Picard correction with vanishing-at-start control

“Causal displacement” names the factor t-s and exact startup agreement. It
makes no stochastic adaptedness claim: interpolation nodes remain panelwise.
The existing logarithmic nodal operator bound is retained exactly.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ)

/-- Every mathematical iterate agrees exactly with Euler throughout startup, without a prefix event. -/
theorem canonicalCoarsePicard_startup_correction_zero (hh : 0 < h)
    (z : EuclideanSpace ℝ ι) (k : ℕ) {t : ℝ}
    (ht : t∈directCoarseStartupInterval J s h) :
    canonicalCoarsePicard prior hJ s h k t z -
      directEulerCurve s z (Channel.posteriorMean prior s z) t = 0 := by
  unfold canonicalCoarsePicard
  rw [directCoarsePicard_on_startup hJ s hh z _ _ k ht, sub_self]

/-- The actual iterate starts at its starting point, independently of any prefix certificate. -/
theorem canonicalCoarsePicard_at_start (hh : 0 < h) (z : EuclideanSpace ℝ ι) (k : ℕ) :
    canonicalCoarsePicard prior hJ s h k s z = z := by
  unfold canonicalCoarsePicard
  exact directCoarsePicard_self hJ s hh z _ _ k

variable (Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The actual nodal array inherits its field bound from the matching panel continuation. -/
theorem coarseTrajectory_prefix_samples_bound (hm : m≤J) (n : ℕ) (hn : n≤m)
    (q j : Fin J) :
    ‖directCoarseSamples hJ s h (Channel.posteriorMean prior s (z w))
      (Channel.posteriorMean prior) (fun t => canonicalCoarsePicard prior hJ s h n t (z w)) q j‖ ≤
      coarseTrajectoryFieldBound J b L := by
  let t := lobattoNode J hJ (directCoarseEndpoint J s h q.castSucc)
    (directCoarseEndpoint J s h q.succ) j
  have ht : t∈directCoarsePanel J s h q :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q)).le j
  have he : (t:ℂ) ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25) :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q))
      (by norm_num) ht
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q he
  have hi := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn
  have hb := (coarseHullField_norm_le prior J s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) n) q (by omega) p.step_pos h3 hC hi
    p.tilt_guard p.epsilon_sq_guard he).trans p.field_bound
  rw [coarseHullField_real prior J s h (z w) (coarsePriorCoefficient prior hJ s h (z w) n)
    q Cstar (by omega) p.step_pos (by linarith) t hς, LinearIsometry.norm_map] at hb
  unfold directCenteredField at hb
  rw [← canonicalCoarsePicard_eq_prior_hull prior hJ s h (z w) p.step_pos n q ht] at hb
  exact hb

/-- The actual next iterate's correction on the whole closed step vanishes at the starting time. -/
theorem coarseTrajectory_prefix_causal_displacement (hm : m≤J) (n : ℕ) (hn : n<m)
    {t : ℝ} (ht : t∈Icc s (s+h)) :
    ‖canonicalCoarsePicard prior hJ s h (n+1) t (z w) -
      directEulerCurve s (z w) (Channel.posteriorMean prior s (z w)) t‖ ≤
      (6+2*Real.log ((J-1:ℕ):ℝ))*coarseTrajectoryFieldBound J b L*(t-s) := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N+1 := ⟨J-1, by omega⟩
  have hN : 0<N := by omega
  have hB : ∀ q : Fin (N+1),
      ‖directCoarseSamples hJ s h (Channel.posteriorMean prior s (z w))
        (Channel.posteriorMean prior) (fun u => canonicalCoarsePicard prior hJ s h n u (z w)) q‖ ≤
        coarseTrajectoryFieldBound (N+1) b L := by
    intro q
    apply (pi_norm_le_iff_of_nonneg (by unfold coarseTrajectoryFieldBound; positivity)).2
    intro j
    exact coarseTrajectory_prefix_samples_bound prior hJ s h Cstar eps L b d1 z g0 g1 gs
      w m hg p h3 hC heps hepsL hm n hn.le q j
  have hb := norm_directCoarseNodalIntegral_le_log hN s p.step_pos
    (directCoarseSamples hJ s h (Channel.posteriorMean prior s (z w))
      (Channel.posteriorMean prior) (fun u => canonicalCoarsePicard prior hJ s h n u (z w))) hB ht
  simpa only [canonicalCoarsePicard, directCoarsePicard, directCoarseUpdate,
    add_sub_cancel_left, Nat.add_sub_cancel] using hb

end SqrtDiffusion.Algorithm.Execution
