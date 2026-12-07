import SqrtDiffusion.Posterior.ComplexMatrixProductNorm
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryRows
import SqrtDiffusion.Algorithm.Execution.CanonicalSignedTrace

/-! # Actual complex-time derivative field of the old Euler row

The matrix is C(u) (I + (exp(u-s)-1) Cs) - exp(u-s) Cs, in that
multiplication order. Its real restriction is the genuine starting-point
derivative, not an assumed holomorphic Jacobian supplier.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι) (q : Fin J)

/-- Explicit complex continuation of the centered Euler field's true starting derivative. -/
def coarseEulerFieldDerivativeMatrix (u : ℂ) (i j : ι) : ℂ :=
  coarseHullCovariance prior J s h Cstar z (fun _ _ => 0) q u i j +
    (Complex.exp (u-(s:ℂ))-1) *
      (∑ k, coarseHullCovariance prior J s h Cstar z (fun _ _ => 0) q u i k *
        (channelCovMat prior s z k j : ℂ)) -
    Complex.exp (u-(s:ℂ)) * (channelCovMat prior s z i j : ℂ)

/-- The derivative is valued in the entry Hilbert space with the exact Frobenius norm. -/
def coarseEulerFieldDerivativeComplex (u : ℂ) : EuclideanSpace ℂ (ι × ι) :=
  complexMatrixEuclidean (coarseEulerFieldDerivativeMatrix prior J s h Cstar z q u)

/-- Holomorphy follows from actual normalized covariance moments on their derived open domain. -/
theorem differentiableOn_coarseEulerFieldDerivativeComplex {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (coarseEulerFieldDerivativeComplex prior J s h Cstar z q)
      (coarseHullAnalyticOpen prior J s h Cstar z (fun _ _ => 0) q) := by
  have hM : DifferentiableOn ℂ (coarseEulerFieldDerivativeMatrix prior J s h Cstar z q)
      (coarseHullAnalyticOpen prior J s h Cstar z (fun _ _ => 0) q) := by
    apply differentiableOn_pi.mpr
    intro i
    apply differentiableOn_pi.mpr
    intro j
    have hv : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (u-(s:ℂ)))
        (coarseHullAnalyticOpen prior J s h Cstar z (fun _ _ => 0) q) :=
      (Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).differentiableOn
    have hC := differentiableOn_coarseHullCovariance prior J s h Cstar z (fun _ _ => 0) q hexp
    exact ((hC i j).add ((hv.sub_const 1).mul
      (DifferentiableOn.fun_sum (fun k _ => (hC i k).mul_const (channelCovMat prior s z k j : ℂ))))).sub
      (hv.mul_const (channelCovMat prior s z i j : ℂ))
  exact complexMatrixEuclideanCLM.differentiable.comp_differentiableOn hM

variable [DecidableEq ι]
variable (hJ : 2≤J)

/-- Actual real Euler-row derivatives are precisely the restriction of this matrix continuation. -/
theorem coarseEulerFieldDerivativeComplex_real (hh : 0<h) (hC : 0<Cstar) (t : ℝ)
    (hς : hullTotalWeight s h (t:ℂ)≠0) :
    coarseEulerFieldDerivativeComplex prior J s h Cstar z q (t:ℂ)=
      clmComplexEuclidean (canonicalCoarseFieldDeriv prior hJ s h 0 t z) := by
  have hCov (i j : ι) := coarseHullCovariance_real prior J s h z (fun _ _ => 0) q Cstar
    (by omega) hh hC t hς i j
  have hcurve := canonicalCoarsePicard_zero_eq_hull prior hJ s h z q t
  have hCovR (i j : ι) : coarseHullCovariance prior J s h Cstar z (fun _ _ => 0) q (t:ℂ) i j=
      (channelCovMat prior t (canonicalCoarsePicard prior hJ s h 0 t z) i j : ℂ) := by
    rw [hCov,← hcurve]
    rfl
  have hmat : clmMatrix (canonicalCoarseFieldDeriv prior hJ s h 0 t z)=
      channelCovMat prior t (canonicalCoarsePicard prior hJ s h 0 t z) +
      (Real.exp (t-s)-1) •
        (channelCovMat prior t (canonicalCoarsePicard prior hJ s h 0 t z)*channelCovMat prior s z) -
      Real.exp (t-s) • channelCovMat prior s z := by
    unfold canonicalCoarseFieldDeriv
    simp only [clmMatrix, map_sub, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul]
    change clmMatrix ((Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h 0 t z)).comp
      (canonicalCoarseJacobian prior hJ s h 0 t z)) -
      clmMatrix (Real.exp (t-s) • Channel.posteriorCovariance prior s z)=_
    rw [clmMatrix_comp,clmMatrix_smul,clmMatrix_posteriorCovariance,canonicalCoarseJacobian_zero,
      eulerJacobian,clmMatrix_add,clmMatrix_id,clmMatrix_smul,clmMatrix_posteriorCovariance,
      Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
  ext ij
  change coarseEulerFieldDerivativeMatrix prior J s h Cstar z q (t:ℂ) ij.1 ij.2=
    (clmMatrix (canonicalCoarseFieldDeriv prior hJ s h 0 t z) ij.1 ij.2 : ℂ)
  rw [hmat]
  unfold coarseEulerFieldDerivativeMatrix
  simp only [hCovR,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_exp,Complex.ofReal_one]

end SqrtDiffusion.Algorithm.Execution
