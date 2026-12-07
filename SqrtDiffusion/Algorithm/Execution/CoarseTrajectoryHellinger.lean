import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullHellinger
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryClosure

/-! # Actual coarse finite-prefix posterior Hellinger control

These are latent posterior laws. The earlier-only prefix allows n = m and
m = J; P_J is a mathematical output, not another executed score row.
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
include hg p h3 hC heps hepsL

/-- Hellinger square for the actual starting and current latent posteriors on a closed panel. -/
theorem coarseTrajectory_prefix_hellinger (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    squaredHellinger (Channel.posterior prior s (z w))
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w))) ≤
      64*interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
  have he : (t:ℂ) ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25) :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q))
      (by norm_num) ht
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q he
  obtain ⟨hL2, hb⟩ := coarseTrajectory_prefix_likelihood prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q he
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h (z w) p.step_pos n q ht]
  exact (squaredHellinger_coarseHullCurve_le prior J s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) n) q (by omega) p.step_pos
    (by linarith) t hς hL2).trans hb

/-- Actual last endpoint, including J = 2 and the final mathematical iterate P_J. -/
theorem coarseTrajectory_prefix_endpoint_hellinger (hm : m≤J) (n : ℕ) (hn : n≤m) :
    squaredHellinger (Channel.posterior prior s (z w))
      (Channel.posterior prior (s+h) (canonicalCoarsePicard prior hJ s h n (s+h) (z w))) ≤
      64*interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
  let q : Fin J := ⟨J-1, by omega⟩
  have he : directCoarseEndpoint J s h q.succ = s+h := by
    have hq : q.succ = Fin.last J := by ext; dsimp [q]; omega
    rw [hq, directCoarseEndpoint_last]
  have ht : s+h ∈ directCoarsePanel J s h q := by
    have hw := (directCoarsePanel_width_pos J s p.step_pos q).le
    change directCoarseEndpoint J s h q.castSucc ≤ s+h ∧
      s+h ≤ directCoarseEndpoint J s h q.succ
    rw [he] at hw ⊢
    exact ⟨by linarith, le_rfl⟩
  exact coarseTrajectory_prefix_hellinger prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm n hn q ht

end SqrtDiffusion.Algorithm.Execution
