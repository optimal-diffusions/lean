import SqrtDiffusion.Predictor.RhoJ.CoarseCovarianceTrace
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
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusPrefix
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTimeJacobian
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual old-row covariance–Jacobian trace bounds

The covariance is certified only through row m; the Jacobian theorem's extra
next row cannot be substituted here. All physical paired node indices and the
time displacement t−s are retained. No Jeffreys estimate is inferred.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior hg p h3 hC heps hepsL

/-- The exact final term of the nodal trace identity has its source-sized causal bound. -/
theorem coarseCovarianceTrace_node (hm : m≤J) (k : ℕ) (hk : k≤m) (a : Fin J × Fin J) :
    |Channel.operatorTrace
      ((Channel.posteriorCovariance prior (directCoarseNode hJ s h a)
        (canonicalCoarsePicard prior hJ s h k (directCoarseNode hJ s h a) z)).comp
        (canonicalCoarseJacobian prior hJ s h k (directCoarseNode hJ s h a) z -
          ContinuousLinearMap.id ℝ _))| ≤
      6*lebesgueLog (J-1)*(directCoarseNode hJ s h a-s)*(7584*L)^2 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hcov := (coarseFrobenius_node_covariance cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a).2
  have hjac := (coarseTimeJacobian_prefix cρ prior hprior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k (by omega)
    (directCoarseNode hJ s h a) (directCoarseNode_mem hJ s p.step_pos a)).2
  have hM : 0≤7584*L := by have := p.tolerance_pos; positivity
  calc
    _ ≤ Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior (directCoarseNode hJ s h a)
        (canonicalCoarsePicard prior hJ s h k (directCoarseNode hJ s h a) z))) *
      Real.sqrt (clmFrobeniusSq (canonicalCoarseJacobian prior hJ s h k
        (directCoarseNode hJ s h a) z-ContinuousLinearMap.id ℝ _)) :=
      abs_operatorTrace_comp_le_frobenius _ _
    _ ≤ (7584*L)*(6*lebesgueLog (J-1)*(directCoarseNode hJ s h a-s)*(7584*L)) :=
      mul_le_mul hcov hjac (Real.sqrt_nonneg _) hM
    _ = _ := by ring

/-- The whole-step corollary preserves the same certified-row chronology. -/
theorem coarseCovarianceTrace_node_le_step (hm : m≤J) (k : ℕ) (hk : k≤m)
    (a : Fin J × Fin J) :
    |Channel.operatorTrace
      ((Channel.posteriorCovariance prior (directCoarseNode hJ s h a)
        (canonicalCoarsePicard prior hJ s h k (directCoarseNode hJ s h a) z)).comp
        (canonicalCoarseJacobian prior hJ s h k (directCoarseNode hJ s h a) z -
          ContinuousLinearMap.id ℝ _))| ≤ 6*lebesgueLog (J-1)*h*(7584*L)^2 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  refine (coarseCovarianceTrace_node cρ prior hprior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k hk a).trans ?_
  have ht := (directCoarseNode_mem hJ s p.step_pos a).2
  have hΛ := lebesgueLog_nonneg (J-1)
  gcongr
  linarith

end SqrtDiffusion.RhoJ.ExpG

