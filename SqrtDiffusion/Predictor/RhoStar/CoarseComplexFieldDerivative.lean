import SqrtDiffusion.Algorithm.Execution.CoarseComplexJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.PanelLocalAnalyticIntegral
import SqrtDiffusion.Algorithm.Execution.CoarseComplexFieldDerivative
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual centered derivative fields on their panel-local normalized domains -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2≤J) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
variable [RhoStarOK J cρ]

/-- Exact ordered product of the actual complex covariance and the continued Jacobian. -/
def coarseFieldDerivativeMatrix (k : ℕ) (q : Fin J) (u : ℂ) (i j : ι) : ℂ :=
  (∑ l, coarseHullCovariance cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q u i l *
    coarseJacobianComplex prior hJ s h z k q u (l,j)) -
      Complex.exp (u-(s:ℂ))*(channelCovMat prior s z i j : ℂ)

def coarseFieldDerivativeComplex (k : ℕ) (q : Fin J) (u : ℂ) : EuclideanSpace ℂ (ι×ι) :=
  complexMatrixEuclidean (coarseFieldDerivativeMatrix cρ prior hJ s h Cstar z k q u)

theorem differentiableOn_coarseFieldDerivativeComplex {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) (k : ℕ) (q : Fin J) :
    DifferentiableOn ℂ (coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k q)
      (coarseHullAnalyticOpen cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q) := by
  have hM : DifferentiableOn ℂ (coarseFieldDerivativeMatrix cρ prior hJ s h Cstar z k q)
      (coarseHullAnalyticOpen cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q) := by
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

/-- The real restriction is the actual old-row field derivative, with product order retained. -/
theorem coarseFieldDerivativeComplex_real (hh : 0<h) (hC : 0<Cstar)
    (k : ℕ) (q : Fin J) {t : ℝ} (ht : t∈directCoarsePanel J s h q)
    (hς : hullTotalWeight s h (t:ℂ)≠0) :
    coarseFieldDerivativeComplex cρ prior hJ s h Cstar z k q (t:ℂ)=
      clmComplexEuclidean (canonicalCoarseFieldDeriv prior hJ s h k t z) := by
  have hCovR (i j : ι) : coarseHullCovariance cρ prior J s h Cstar z
      (coarsePriorCoefficient prior hJ s h z k) q (t:ℂ) i j=
      (channelCovMat prior t (canonicalCoarsePicard prior hJ s h k t z) i j : ℂ) := by
    rw [coarseHullCovariance_real cρ prior J s h z _ q Cstar (by omega) hh hC t hς,
      ← canonicalCoarsePicard_eq_prior_hull prior hJ s h z hh k q ht]
    rfl
  have hA := coarseJacobianComplex_real prior hJ s h z hh k q ht
  have hmat : clmMatrix (canonicalCoarseFieldDeriv prior hJ s h k t z)=
      channelCovMat prior t (canonicalCoarsePicard prior hJ s h k t z)*
        clmMatrix (canonicalCoarseJacobian prior hJ s h k t z) -
        Real.exp (t-s) • channelCovMat prior s z := by
    unfold canonicalCoarseFieldDeriv
    simp only [clmMatrix,map_sub,ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_smul]
    change clmMatrix ((Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h k t z)).comp
      (canonicalCoarseJacobian prior hJ s h k t z)) -
      clmMatrix (Real.exp (t-s) • Channel.posteriorCovariance prior s z)=_
    rw [clmMatrix_comp,clmMatrix_smul,clmMatrix_posteriorCovariance,clmMatrix_posteriorCovariance]
    rfl
  ext ij
  change coarseFieldDerivativeMatrix cρ prior hJ s h Cstar z k q (t:ℂ) ij.1 ij.2=
    (clmMatrix (canonicalCoarseFieldDeriv prior hJ s h k t z) ij.1 ij.2 : ℂ)
  rw [hmat]
  unfold coarseFieldDerivativeMatrix
  rw [hA]
  simp only [hCovR,clmComplexEuclidean,complexMatrixEuclidean,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_exp]

end SqrtDiffusion.RhoStar
