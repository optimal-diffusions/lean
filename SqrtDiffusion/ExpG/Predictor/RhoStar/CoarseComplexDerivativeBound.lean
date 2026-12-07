import SqrtDiffusion.Predictor.RhoStar.CoarseComplexDerivativeBound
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexFieldDerivative
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Quantitative complex derivative field bound from the Jacobian induction invariant -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale PositiveTrajectoryTested)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2≤J) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
variable [RhoStarOK J cρ]
variable (b d1 L : ℝ) (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (k : ℕ)
variable (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (rhoJ cρ J) z (coarsePriorCoefficient prior hJ s h z k))
  (12*L) (16*d1) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar))
include p h3 hC hT

theorem coarseFieldDerivativeComplex_norm_le (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J))
    (hA : ‖coarseJacobianComplex prior hJ s h z k q u-
      clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤1) :
    ‖coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k q u‖≤20000*L := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  let C : Matrix ι ι ℂ := coarseHullCovariance cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z k) q u
  let A : Matrix ι ι ℂ := fun i j => coarseJacobianComplex prior hJ s h z k q u (i,j)
  let Cs : Matrix ι ι ℂ := fun i j => (channelCovMat prior s z i j : ℂ)
  let v : ℂ := Complex.exp (u-(s:ℂ))
  have hcov : complexFrobeniusNorm C≤7584*L :=
    (coarseHullCovariance_norm_le cρ prior J s h Cstar z _ q (by omega)
      p.step_pos h3 hC hT p.tilt_guard hu).trans_eq (by ring)
  have hcs : complexFrobeniusNorm Cs≤12*L := by
    change complexFrobeniusNorm (fun i j => (channelCovarianceMatrix prior s z i j : ℂ))≤12*L
    rw [← sqrt_frobeniusSq_eq_complexFrobeniusNorm]
    exact hT.cov_start
  have ha : complexFrobeniusNorm (A-1)≤1 := by
    change complexFrobeniusNorm (fun i j => (coarseJacobianComplex prior hJ s h z k q u (i,j):ℂ)-(1:Matrix ι ι ℂ) i j)≤1
    rw [complexFrobeniusNorm_unflatten_sub_one]
    exact hA
  have hv : ‖v‖≤2 := coarseHull_scale_le_two cρ J s h q p.step_pos h3 hu
  have hL := p.tolerance_pos
  change ‖complexMatrixEuclidean (coarseFieldDerivativeMatrix cρ prior hJ s h Cstar z k q u)‖≤_
  rw [← complexFrobeniusNorm_eq_euclideanNorm]
  change complexFrobeniusNorm (C*A-v • Cs)≤_
  calc
    _ ≤ complexFrobeniusNorm C+complexFrobeniusNorm C*complexFrobeniusNorm (A-1)+
        ‖v‖*complexFrobeniusNorm Cs := complexFrobeniusNorm_fieldDerivative_le C A Cs v
    _ ≤ 7584*L+7584*L*1+2*(12*L) :=
      add_le_add (add_le_add hcov (mul_le_mul hcov ha (Real.sqrt_nonneg _) (by positivity)))
        (mul_le_mul hv hcs (Real.sqrt_nonneg _) (by norm_num))
    _ ≤ _ := by nlinarith [p.tolerance_pos]

theorem analyticOnBernsteinEllipse_coarseFieldDerivativeComplex (q : Fin J)
    (hA : ∀ u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J),
      ‖coarseJacobianComplex prior hJ s h z k q u-
        clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤1) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) (20000*L)
      (coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k q) := by
  have hθpos : 0 < ϑ := hT.theta_pos
  have hθle : ϑ ≤ 1 / 32 := hT.theta_le
  apply AnalyticOnBernsteinEllipse.of_filled_bound (rhoJ_ge_one cρ J)
    (isOpen_coarseHullAnalyticOpen cρ prior J s h Cstar z _ q hT.exp_start)
    (differentiableOn_coarseFieldDerivativeComplex cρ prior hJ s h Cstar z hT.exp_start k q)
  · rw [joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_coarseHullAnalyticOpen cρ prior J s h Cstar z _ q
      (by omega) p.step_pos h3 hC hT p.tilt_guard
  · intro u hu
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact coarseFieldDerivativeComplex_norm_le cρ prior hJ s h Cstar z b d1 L p h3 hC k hT q hu (hA u hu)

end SqrtDiffusion.RhoStar.ExpG

