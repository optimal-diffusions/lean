import SqrtDiffusion.Predictor.RhoStar.CoarseComplexTraceData
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseWeightedRadialBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexDerivativeBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexFieldDerivative
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexJacobianInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullAbsoluteMoments
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseWeightedKL
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Literal holomorphic continuation of the five actual signed-trace terms

Vector squares and matrix traces are bilinear. The last pairing retains the
order Cov.comp(Jacobian-id). The real restriction is the existing canonical
trace data for the same old row, without a trace-bound assumption.
-/
noncomputable section
namespace SqrtDiffusion.RhoStar.ExpG
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Predictor Posterior Parameters
open scoped BigOperators RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι) (k : ℕ) (q : Fin J)

variable (ϑ) in
def coarseComplexTraceOpen : Set ℂ :=
  coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q ∩
    complexExpDenominatorDomain s

omit [DecidableEq ι] in
theorem differentiableOn_coarseComplexCovariance {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    DifferentiableOn ℂ (coarseComplexCovariance cρ prior hJ s h Cstar z k q)
      (coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q) := by
  apply complexMatrixEuclideanCLM.differentiable.comp_differentiableOn
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro j
  exact differentiableOn_coarseHullCovariance cρ prior J s h Cstar z _ q hexp i j

omit [DecidableEq ι] in
theorem isOpen_coarseComplexTraceOpen {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    IsOpen (coarseComplexTraceOpen ϑ cρ prior hJ s h Cstar z k q) :=
  (isOpen_coarseHullAnalyticOpen cρ prior J s h Cstar z _ q hexp).inter
    (isOpen_complexExpDenominatorDomain s)

theorem differentiableOn_coarseComplexTraceData {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    DifferentiableOn ℂ (coarseComplexTraceData cρ prior hJ s h Cstar z k q)
      (coarseComplexTraceOpen ϑ cρ prior hJ s h Cstar z k q) := by
  let U := coarseComplexTraceOpen ϑ cρ prior hJ s h Cstar z k q
  let d := coarsePriorCoefficient prior hJ s h z k
  have hv : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (u-(s:ℂ))) U := by fun_prop
  have hvm : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (u-(s:ℂ))-1) U := hv.sub_const 1
  have hquot : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (u-(s:ℂ))/(Complex.exp (u-(s:ℂ))-1)) U :=
    hv.div hvm (fun u hu => hu.2)
  have htwo (u : ℂ) : 2*Complex.exp (u-(s:ℂ))≠0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hp : DifferentiableOn ℂ (fun u : ℂ => (Complex.exp (u-(s:ℂ))+1)/(2*Complex.exp (u-(s:ℂ)))) U :=
    (hv.add_const 1).div (hv.const_mul 2) (fun u _ => htwo u)
  have hm : DifferentiableOn ℂ (fun u : ℂ => (Complex.exp (u-(s:ℂ))-1)/(2*Complex.exp (u-(s:ℂ)))) U :=
    hvm.div (hv.const_mul 2) (fun u _ => htwo u)
  have hf : DifferentiableOn ℂ (coarseHullField cρ prior J s h Cstar z d q) U :=
    (differentiableOn_coarseHullField cρ prior J s h Cstar z d q hexp).mono inter_subset_left
  have hj : DifferentiableOn ℂ (coarseHullCenteredJeffreys cρ prior J s h Cstar z d q) U :=
    (differentiableOn_coarseHullCenteredJeffreys cρ prior J s h Cstar z d q hexp).mono inter_subset_left
  have ht : DifferentiableOn ℂ (coarseHullScalarTrace cρ prior J s h Cstar z d q) U :=
    (differentiableOn_coarseHullScalarTrace cρ prior J s h Cstar z d q hexp).mono inter_subset_left
  have hc : DifferentiableOn ℂ (coarseComplexCovariance cρ prior hJ s h Cstar z k q) U :=
    (differentiableOn_coarseComplexCovariance cρ prior hJ s h Cstar z k q hexp).mono inter_subset_left
  exact ((((hquot.mul hj).add (hp.mul (differentiableOn_complexBilinearDot hf hf))).sub
    (hquot.mul (differentiableOn_complexBilinearDot
      (differentiable_coarseCorrectionComplex prior hJ s h z k q).differentiableOn hf))).sub
    (hm.mul (ht.add ((hv.pow 2).mul_const _)))).sub
    (differentiableOn_complexTracePair hc
      ((differentiable_coarseJacobianComplex prior hJ s h z k q).differentiableOn.sub_const _))

end SqrtDiffusion.RhoStar.ExpG

