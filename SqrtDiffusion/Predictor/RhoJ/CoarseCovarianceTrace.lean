import SqrtDiffusion.Predictor.RhoJ.CoarseTimeJacobian
import SqrtDiffusion.Posterior.OperatorTraceFrobenius
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusPrefix
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Algorithm.Execution.CoarseCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual old-row covariance–Jacobian trace bounds

The covariance is certified only through row m; the Jacobian theorem's extra
next row cannot be substituted here. All physical paired node indices and the
time displacement t−s are retained. No Jeffreys estimate is inferred.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoJ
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
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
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
  refine (coarseCovarianceTrace_node cρ prior hprior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k hk a).trans ?_
  have ht := (directCoarseNode_mem hJ s p.step_pos a).2
  have hΛ := lebesgueLog_nonneg (J-1)
  gcongr
  linarith

end SqrtDiffusion.RhoJ
