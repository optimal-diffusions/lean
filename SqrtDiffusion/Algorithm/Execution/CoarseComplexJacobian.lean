import SqrtDiffusion.Predictor.PanelLocalAnalyticIntegral
import SqrtDiffusion.Algorithm.Execution.CoarseEulerAnalyticDerivative

/-! # Actual panel-local complex Jacobians of every canonical Picard row
The continuation is the finite original integral of genuine real nodal derivatives.
Its real identification is proved, not provided as an analytic supplier premise. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2≤J) (s h : ℝ) (z : EuclideanSpace ℝ ι)

/-- Original paired-node derivative data in the exact complex entry Hilbert space. -/
def coarseDerivativeSamples (k : ℕ) (q r : Fin J) : EuclideanSpace ℂ (ι×ι) :=
  clmComplexEuclidean (canonicalCoarseFieldDeriv prior hJ s h k (directCoarseNode hJ s h (q,r)) z)

/-- Entire Euler matrix, independent of the panel. -/
def coarseEulerJacobianComplex (u : ℂ) : EuclideanSpace ℂ (ι×ι) :=
  clmComplexEuclidean (ContinuousLinearMap.id ℝ _) +
    (Complex.exp (u-(s:ℂ))-1) • clmComplexEuclidean (Channel.posteriorCovariance prior s z)

/-- Entire-in-time continuation on each original panel; no global panel patch is asserted. -/
def coarseJacobianComplex : ℕ → Fin J → ℂ → EuclideanSpace ℂ (ι×ι)
  | 0, _, u => coarseEulerJacobianComplex prior s z u
  | k+1, q, u => coarseEulerJacobianComplex prior s z u +
      coarseNodalIntegralC hJ s h (coarseDerivativeSamples prior hJ s h z k) q u

theorem differentiable_coarseJacobianComplex (k : ℕ) (q : Fin J) :
    Differentiable ℂ (coarseJacobianComplex prior hJ s h z k q) := by
  have he : Differentiable ℂ (coarseEulerJacobianComplex prior s z) :=
    (differentiable_const _).add (((Complex.differentiable_exp.comp
      (differentiable_id.sub_const (s:ℂ))).sub_const 1).smul_const _)
  cases k with
  | zero => exact he
  | succ k => exact he.add (differentiable_coarseNodalIntegralC hJ s h _ q)

theorem coarseEulerJacobianComplex_real (t : ℝ) :
    coarseEulerJacobianComplex prior s z (t:ℂ)=clmComplexEuclidean (eulerJacobian prior s (t-s) z) := by
  unfold coarseEulerJacobianComplex eulerJacobian
  rw [map_add,map_smul]
  simp only [← Complex.ofReal_sub,← Complex.ofReal_exp,← Complex.ofReal_one,Complex.coe_smul]

/-- Every real panel restriction is exactly the canonical starting-point Jacobian. -/
theorem coarseJacobianComplex_real (hh : 0<h) (k : ℕ) (q : Fin J) {t : ℝ}
    (ht : t∈directCoarsePanel J s h q) :
    coarseJacobianComplex prior hJ s h z k q (t:ℂ)=
      clmComplexEuclidean (canonicalCoarseJacobian prior hJ s h k t z) := by
  cases k with
  | zero => exact coarseEulerJacobianComplex_real prior s z t
  | succ k =>
    rw [coarseJacobianComplex,coarseEulerJacobianComplex_real,coarseNodalIntegralC_real hJ s hh _ q ht,
      canonicalCoarseJacobian_succ,map_add]
    congr 1
    change directCoarseOp hJ s h (fun p => clmComplexEuclidean
      (canonicalCoarseFieldDeriv prior hJ s h k (directCoarseNode hJ s h p) z)) t=_
    rw [directCoarseOp_eq_linOp]
    simp only [linOp,map_sum,map_smul]
    rfl

/-- Explicit identification with the genuine derivative under the actual prior moment. -/
theorem coarseJacobianComplex_eq_fderiv (hp : MemLp id 2 prior) (hh : 0<h)
    (k : ℕ) (q : Fin J) {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    coarseJacobianComplex prior hJ s h z k q (t:ℂ)=
      clmComplexEuclidean (fderiv ℝ (canonicalCoarsePicard prior hJ s h k t) z) := by
  rw [(hasFDerivAt_canonicalCoarsePicard prior hJ s h hp k t z).fderiv]
  exact coarseJacobianComplex_real prior hJ s h z hh k q ht

end SqrtDiffusion.Algorithm.Execution
