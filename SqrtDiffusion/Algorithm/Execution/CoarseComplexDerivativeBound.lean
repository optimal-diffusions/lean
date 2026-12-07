import SqrtDiffusion.Algorithm.Execution.CoarseComplexFieldDerivative
import SqrtDiffusion.Posterior.ComplexMatrixDeviationNorm
import SqrtDiffusion.Parameters.CoarseComplexJacobianBudget

/-! # Quantitative complex derivative field bound from the Jacobian induction invariant -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2≤J) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
variable (b d1 L : ℝ) (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (k : ℕ)
variable (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
  (hullAuxPoint prior J s h Cstar (26/25) z (coarsePriorCoefficient prior hJ s h z k))
  (12*L) (16*d1) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar))
include p h3 hC hT

theorem coarseFieldDerivativeComplex_norm_le (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25))
    (hA : ‖coarseJacobianComplex prior hJ s h z k q u-
      clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤1) :
    ‖coarseFieldDerivativeComplex prior hJ s h Cstar z k q u‖≤20000*L := by
  let C : Matrix ι ι ℂ := coarseHullCovariance prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z k) q u
  let A : Matrix ι ι ℂ := fun i j => coarseJacobianComplex prior hJ s h z k q u (i,j)
  let Cs : Matrix ι ι ℂ := fun i j => (channelCovMat prior s z i j : ℂ)
  let v : ℂ := Complex.exp (u-(s:ℂ))
  have hcov : complexFrobeniusNorm C≤7584*L :=
    (coarseHullCovariance_norm_le prior J s h Cstar z _ q (by omega)
      p.step_pos h3 hC hT p.tilt_guard hu).trans_eq (by ring)
  have hcs : complexFrobeniusNorm Cs≤12*L := by
    change complexFrobeniusNorm (fun i j => (channelCovarianceMatrix prior s z i j : ℂ))≤12*L
    rw [← sqrt_frobeniusSq_eq_complexFrobeniusNorm]
    exact hT.cov_start
  have ha : complexFrobeniusNorm (A-1)≤1 := by
    change complexFrobeniusNorm (fun i j => (coarseJacobianComplex prior hJ s h z k q u (i,j):ℂ)-(1:Matrix ι ι ℂ) i j)≤1
    rw [complexFrobeniusNorm_unflatten_sub_one]
    exact hA
  have hv : ‖v‖≤2 := coarseHull_scale_le_two J s h q p.step_pos h3 hu
  have hL := p.tolerance_pos
  change ‖complexMatrixEuclidean (coarseFieldDerivativeMatrix prior hJ s h Cstar z k q u)‖≤_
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
      (directCoarseEndpoint J s h q.succ) (26/25),
      ‖coarseJacobianComplex prior hJ s h z k q u-
        clmComplexEuclidean (ContinuousLinearMap.id ℝ _)‖≤1) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25) (20000*L)
      (coarseFieldDerivativeComplex prior hJ s h Cstar z k q) := by
  apply AnalyticOnBernsteinEllipse.of_filled_bound (by norm_num : (1:ℝ)≤26/25)
    (isOpen_coarseHullAnalyticOpen prior J s h Cstar z _ q hT.exp_start)
    (differentiableOn_coarseFieldDerivativeComplex prior hJ s h Cstar z hT.exp_start k q)
  · rw [joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_coarseHullAnalyticOpen prior J s h Cstar z _ q
      (by omega) p.step_pos h3 hC hT p.tilt_guard
  · intro u hu
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact coarseFieldDerivativeComplex_norm_le prior hJ s h Cstar z b d1 L p h3 hC k hT q hu (hA u hu)

end SqrtDiffusion.Algorithm.Execution
