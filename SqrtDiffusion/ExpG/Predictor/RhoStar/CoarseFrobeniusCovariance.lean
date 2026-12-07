import SqrtDiffusion.Predictor.RhoStar.CoarseFrobeniusCovariance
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual accepted-prefix covariance supplies the pointwise derivative inputs

Only the dimension-free norm helper is used from PicardInjectivity. No chord or
injectivity assertion is made. The complete paired Lobatto indices are retained. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 heps hepsL

/-- The actual baseline, not a separately assumed covariance certificate. -/
theorem coarseFrobenius_start_covariance :
    ‖Channel.posteriorCovariance prior s z‖≤7584*L ∧
    Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s z))≤7584*L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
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
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have ht : directCoarseNode hJ s h ij∈directCoarsePanel J s h ij.1 :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos ij.1)).le ij.2
  have hf := coarseTrajectory_prefix_covariance cρ prior hJ s h Cstar eps L b d1 z m hg
    p h3 hC heps hepsL hm r hr ij.1 ht
  have hc : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior (directCoarseNode hJ s h ij)
      (canonicalCoarsePicard prior hJ s h r (directCoarseNode hJ s h ij) z)))≤7584*L := by
    simpa only [clmFrobeniusSq_posteriorCovariance,channelCovMat] using hf
  exact ⟨(norm_le_sqrt_clmFrobeniusSq _).trans hc,hc⟩
end SqrtDiffusion.RhoStar.ExpG

