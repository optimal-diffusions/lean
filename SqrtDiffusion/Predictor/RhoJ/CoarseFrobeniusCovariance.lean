import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.PicardInjectivity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Algorithm.Execution.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual accepted-prefix covariance supplies the pointwise derivative inputs

Only the dimension-free norm helper is used from PicardInjectivity. No chord or
injectivity assertion is made. The complete paired Lobatto indices are retained. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 heps hepsL

/-- The actual baseline, not a separately assumed covariance certificate. -/
theorem coarseFrobenius_start_covariance :
    ‖Channel.posteriorCovariance prior s z‖≤7584*L ∧
    Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s z))≤7584*L := by
  have hc := (coarseTrajectoryGoodPrefix_prefix cρ prior hJ s h Cstar eps L b d1 z m hg p h3 heps hepsL).1
  have hf : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s z))≤7584*L := by
    rw [clmFrobeniusSq_posteriorCovariance]
    change Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤_
    exact hc.trans (by nlinarith [p.tolerance_pos])
  exact ⟨(norm_le_sqrt_clmFrobeniusSq _).trans hf,hf⟩

include hC
/-- CP22 supplies every actual node of every preceding row, without a nodal callback. -/
theorem coarseFrobenius_node_covariance (hm : m≤J) (r : ℕ) (hr : r≤m)
    (ij : Fin J × Fin J) :
    ‖Channel.posteriorCovariance prior (directCoarseNode hJ s h ij)
      (canonicalCoarsePicard prior hJ s h r (directCoarseNode hJ s h ij) z)‖≤7584*L ∧
    Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior (directCoarseNode hJ s h ij)
      (canonicalCoarsePicard prior hJ s h r (directCoarseNode hJ s h ij) z)))≤7584*L := by
  have ht : directCoarseNode hJ s h ij∈directCoarsePanel J s h ij.1 :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos ij.1)).le ij.2
  have hf := coarseTrajectory_prefix_covariance cρ prior hJ s h Cstar eps L b d1 z m hg
    p h3 hC heps hepsL hm r hr ij.1 ht
  have hc : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior (directCoarseNode hJ s h ij)
      (canonicalCoarsePicard prior hJ s h r (directCoarseNode hJ s h ij) z)))≤7584*L := by
    simpa only [clmFrobeniusSq_posteriorCovariance,channelCovMat] using hf
  exact ⟨(norm_le_sqrt_clmFrobeniusSq _).trans hc,hc⟩
end SqrtDiffusion.RhoJ
