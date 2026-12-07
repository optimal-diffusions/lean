import SqrtDiffusion.Predictor.RhoStar.CoarseComplexFieldDerivative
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual centered derivative fields on their panel-local normalized domains -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.RhoStar.ExpG
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2≤J) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
variable [RhoStarOK J cρ]

theorem differentiableOn_coarseFieldDerivativeComplex {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (ϑ) D) (k : ℕ) (q : Fin J) :
    DifferentiableOn ℂ (coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k q)
      (coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q) := by
  have hM : DifferentiableOn ℂ (coarseFieldDerivativeMatrix cρ prior hJ s h Cstar z k q)
      (coarseHullAnalyticOpen ϑ cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q) := by
    apply differentiableOn_pi.mpr
    intro i
    apply differentiableOn_pi.mpr
    intro j
    have hA (l : ι) : Differentiable ℂ
        (fun u => coarseJacobianComplex prior hJ s h z k q u (l,j)) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (l,j)).differentiable.comp
        (differentiable_coarseJacobianComplex prior hJ s h z k q)
    have hC := differentiableOn_coarseHullCovariance cρ prior J s h Cstar z
      (coarsePriorCoefficient prior hJ s h z k) q hexp
    exact (DifferentiableOn.fun_sum (fun l _ => (hC i l).mul (hA l).differentiableOn)).sub
      (((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).mul_const
        (channelCovMat prior s z i j : ℂ)).differentiableOn)
  exact complexMatrixEuclideanCLM.differentiable.comp_differentiableOn hM

end SqrtDiffusion.RhoStar.ExpG

