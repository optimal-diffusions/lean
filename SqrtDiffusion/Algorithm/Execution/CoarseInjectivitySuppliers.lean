import SqrtDiffusion.Algorithm.Execution.CoarseFrobeniusCovariance
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryHellinger
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Parameters.CoarseInjectivityMargins

/-! # Literal earlier-good histories supply every real endpoint injectivity input

In particular the final certified row m supplies the correction of P_(m+1).
There is no covariance or good-event hypothesis at an intermediate start.
-/
noncomputable section
open MeasureTheory Set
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
include hg p h3 heps hepsL

/-- The actual starting covariance in exactly the matrix convention of the endpoint theorem. -/
theorem coarseInjectivity_start_covariance :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s (z w))) ≤ 7584*L := by
  have hc := (coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 heps hepsL).1
  exact hc.trans (by nlinarith [p.tolerance_pos])

include hC
/-- Every original paired node of each already controlled mathematical row. -/
theorem coarseInjectivity_node_covariance (hm : m≤J) (r : ℕ) (hr : r≤m)
    (ij : Fin J × Fin J) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (directCoarseNode hJ s h ij)
      (canonicalCoarsePicard prior hJ s h r (directCoarseNode hJ s h ij) (z w)))) ≤ 7584*L := by
  have ht : directCoarseNode hJ s h ij∈directCoarsePanel J s h ij.1 :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos ij.1)).le ij.2
  exact coarseTrajectory_prefix_covariance prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm r hr ij.1 ht

/-- Own-start latent posterior Hellinger at the literal paired node, with no scaled signal substitution. -/
theorem coarseInjectivity_node_hellinger (hm : m≤J) (r : ℕ) (hr : r≤m)
    (ij : Fin J × Fin J) :
    squaredHellinger (Channel.posterior prior s (z w))
      (Channel.posterior prior (directCoarseNode hJ s h ij)
        (canonicalCoarsePicard prior hJ s h r (directCoarseNode hJ s h ij) (z w))) ≤
      64*interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
  have ht : directCoarseNode hJ s h ij∈directCoarsePanel J s h ij.1 :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos ij.1)).le ij.2
  exact coarseTrajectory_prefix_hellinger prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm r hr ij.1 ht

/-- The last controlled row already supplies the next mathematical candidate's causal correction. -/
theorem coarseInjectivity_next_causal_displacement (hm : m≤J) (n : ℕ) (hn : n≤m)
    {t : ℝ} (ht : t∈Icc s (s+h)) :
    ‖canonicalCoarsePicard prior hJ s h (n+1) t (z w) -
      directEulerCurve s (z w) (Channel.posteriorMean prior s (z w)) t‖ ≤
      lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*(t-s) := by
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
      w m hg p h3 hC heps hepsL hm n hn q j
  have hb := norm_directCoarseNodalIntegral_le_log hN s p.step_pos
    (directCoarseSamples hJ s h (Channel.posteriorMean prior s (z w))
      (Channel.posteriorMean prior) (fun u => canonicalCoarsePicard prior hJ s h n u (z w))) hB ht
  simpa only [canonicalCoarsePicard, directCoarsePicard, directCoarseUpdate,
    add_sub_cancel_left, Nat.add_sub_cancel, lebesgueLog] using hb

/-- Uniform target-time supplier through P_(m+1), including the zero Euler row. -/
theorem coarseInjectivity_causal_displacement (hm : m≤J) (k : ℕ) (hk : k≤m+1)
    {t : ℝ} (ht : t∈Icc s (s+h)) :
    ‖canonicalCoarsePicard prior hJ s h k t (z w) -
      directEulerCurve s (z w) (Channel.posteriorMean prior s (z w)) t‖ ≤
      lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*(t-s) := by
  cases k with
  | zero =>
    simp only [canonicalCoarsePicard, directCoarsePicard, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (lebesgueLog_nonneg _)
      (by unfold coarseTrajectoryFieldBound; positivity)) (sub_nonneg.mpr ht.1)
  | succ n =>
    exact coarseInjectivity_next_causal_displacement prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 hC heps hepsL hm n (by omega) ht
end SqrtDiffusion.Algorithm.Execution
