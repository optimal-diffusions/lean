import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.PicardInjectivity

/-! # Actual accepted-prefix covariance supplies the pointwise derivative inputs

Only the dimension-free norm helper is used from PicardInjectivity. No chord or
injectivity assertion is made. The complete paired Lobatto indices are retained. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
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

/-- The actual baseline, not a separately assumed covariance certificate. -/
theorem coarseFrobenius_start_covariance :
    ‖Channel.posteriorCovariance prior s (z w)‖≤7584*L ∧
    Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s (z w)))≤7584*L := by
  have hc := (coarseTrajectoryGoodPrefix_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 heps hepsL).1
  have hf : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s (z w)))≤7584*L := by
    rw [clmFrobeniusSq_posteriorCovariance]
    change Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s (z w)))≤_
    exact hc.trans (by nlinarith [p.tolerance_pos])
  exact ⟨(norm_le_sqrt_clmFrobeniusSq _).trans hf,hf⟩

include hC
/-- CP22 supplies every actual node of every preceding row, without a nodal callback. -/
theorem coarseFrobenius_node_covariance (hm : m≤J) (r : ℕ) (hr : r≤m)
    (ij : Fin J × Fin J) :
    ‖Channel.posteriorCovariance prior (directCoarseNode hJ s h ij)
      (canonicalCoarsePicard prior hJ s h r (directCoarseNode hJ s h ij) (z w))‖≤7584*L ∧
    Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior (directCoarseNode hJ s h ij)
      (canonicalCoarsePicard prior hJ s h r (directCoarseNode hJ s h ij) (z w))))≤7584*L := by
  have ht : directCoarseNode hJ s h ij∈directCoarsePanel J s h ij.1 :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos ij.1)).le ij.2
  have hf := coarseTrajectory_prefix_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm r hr ij.1 ht
  have hc : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior (directCoarseNode hJ s h ij)
      (canonicalCoarsePicard prior hJ s h r (directCoarseNode hJ s h ij) (z w))))≤7584*L := by
    simpa only [clmFrobeniusSq_posteriorCovariance,channelCovMat] using hf
  exact ⟨(norm_le_sqrt_clmFrobeniusSq _).trans hc,hc⟩
end SqrtDiffusion.Algorithm.Execution
