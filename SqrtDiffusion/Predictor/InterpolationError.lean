import SqrtDiffusion.Predictor.ChebyshevCoefficients

/-!
# A dimension-free polynomial-approximation transfer for actual Lobatto interpolation

Polynomial reproduction is proved from Mathlib's scalar Lagrange theorem and
finite vector sums. A supplied degree-`N` polynomial approximation with uniform
error `ε` therefore gives error `(1 + 2 * N) * ε` for the concrete `N + 1`-node
Lobatto interpolant. The coefficient-array norm is never used as a substitute
for the norm of the vector-valued function.

This is a best-polynomial-to-interpolation transfer, not a theorem obtaining
such an approximant from analyticity on a Bernstein ellipse. That analytic
approximation theorem remains a separate obligation.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace SqrtDiffusion.Predictor

variable {J N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation of an explicit vector polynomial with fewer than `J` monomials. -/
def vectorPolynomialEval (c : Fin J → E) (u : ℝ) : E :=
  ∑ r : Fin J, u ^ (r : ℕ) • c r

/-- Scalar polynomial reproduction, expressed through the actual cardinal weights. -/
theorem sum_lagrangeWeight_mul_eval (x : Fin J → ℝ) (hx : Function.Injective x)
    (p : Polynomial ℝ) (hp : p.degree < (J : WithBot ℕ)) (u : ℝ) :
    ∑ j, lagrangeWeight x j u * p.eval (x j) = p.eval u := by
  have heq := Lagrange.eq_interpolate (s := Finset.univ) hx.injOn (by simpa using hp)
  have hev := congrArg (fun q : Polynomial ℝ => q.eval u) heq
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    lagrangeWeight, mul_comm] using hev.symm

/-- Reproduction extends to arbitrary finite vector combinations of scalar polynomials.
No coordinatewise norm estimate or choice of a basis of `E` is used. -/
theorem vectorInterpolate_polynomial_sum {ι : Type*} [Fintype ι]
    (x : Fin J → ℝ) (hx : Function.Injective x)
    (p : ι → Polynomial ℝ) (hp : ∀ r, (p r).degree < (J : WithBot ℕ))
    (c : ι → E) (u : ℝ) :
    vectorInterpolate x (fun j => ∑ r, (p r).eval (x j) • c r) u =
      ∑ r, (p r).eval u • c r := by
  simp only [vectorInterpolate, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_smul, sum_lagrangeWeight_mul_eval x hx (p r) (hp r)]

/-- The monomial coefficient array is reproduced exactly on the whole real line. -/
theorem vectorInterpolate_vectorPolynomialEval (x : Fin J → ℝ)
    (hx : Function.Injective x) (c : Fin J → E) (u : ℝ) :
    vectorInterpolate x (fun j => vectorPolynomialEval c (x j)) u =
      vectorPolynomialEval c u := by
  simpa only [vectorPolynomialEval, eval_pow, eval_X] using
    vectorInterpolate_polynomial_sum x hx (fun r : Fin J => (X : Polynomial ℝ) ^ r.val)
      (fun r => by rw [degree_X_pow]; exact_mod_cast r.isLt) c u

/-- Concrete Lobatto interpolation reproduces every supplied degree-`N` vector polynomial. -/
theorem lobattoInterpolate_vectorPolynomialEval (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (c : Fin (N + 1) → E) (u : ℝ) :
    lobattoInterpolate (by omega : 2 ≤ N + 1) a b
      (fun j => vectorPolynomialEval c (lobattoNode (N + 1) (by omega) a b j)) u =
      vectorPolynomialEval c u :=
  vectorInterpolate_vectorPolynomialEval _ (lobattoNode_injective (by omega) a b hab) c u

/-- Subtraction is an identity of the concrete finite-sum operator. -/
theorem lobattoInterpolate_sub (hJ : 2 ≤ J) (a b : ℝ)
    (v w : Fin J → E) (u : ℝ) :
    lobattoInterpolate hJ a b (v - w) u =
      lobattoInterpolate hJ a b v u - lobattoInterpolate hJ a b w u := by
  simp [lobattoInterpolate, vectorInterpolate, smul_sub, Finset.sum_sub_distrib]

/-- The actual interpolant amplifies a uniform nodal error by at most `2N`. -/
theorem norm_lobattoInterpolate_le_two_degree_of_le (hN : 0 < N) {a b u : ℝ}
    (hab : a < b) (hu : u ∈ Set.Icc a b) (v : Fin (N + 1) → E)
    {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ j, ‖v j‖ ≤ ε) :
    ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v u‖ ≤ 2 * N * ε := by
  apply (norm_lobattoInterpolate_le_two_degree hN hab hu v).trans
  exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hε).mpr hv) (by positivity)

/-- General transfer for a concretely reproduced comparison function. This is
an intermediate algebraic lemma; polynomial reproduction is discharged below. -/
theorem norm_lobattoInterpolate_sub_le_of_reproduced (hN : 0 < N) {a b u : ℝ}
    (hab : a < b) (hu : u ∈ Set.Icc a b) (f p : ℝ → E)
    (hp : lobattoInterpolate (by omega : 2 ≤ N + 1) a b
      (fun j => p (lobattoNode (N + 1) (by omega) a b j)) u = p u)
    {ε : ℝ} (hε : 0 ≤ ε) (happrox : ∀ t ∈ Set.Icc a b, ‖f t - p t‖ ≤ ε) :
    ‖f u - lobattoInterpolate (by omega : 2 ≤ N + 1) a b
      (fun j => f (lobattoNode (N + 1) (by omega) a b j)) u‖ ≤ (1 + 2 * N) * ε := by
  let vf : Fin (N + 1) → E := fun j => f (lobattoNode (N + 1) (by omega) a b j)
  let vp : Fin (N + 1) → E := fun j => p (lobattoNode (N + 1) (by omega) a b j)
  have herr : ∀ j, ‖(vf - vp) j‖ ≤ ε := fun j =>
    happrox _ (lobattoNode_mem (by omega) a b hab.le j)
  have hi := norm_lobattoInterpolate_le_two_degree_of_le hN hab hu (vf - vp) hε herr
  rw [lobattoInterpolate_sub] at hi
  change ‖lobattoInterpolate (by omega) a b vf u -
    lobattoInterpolate (by omega) a b vp u‖ ≤ _ at hi
  change lobattoInterpolate (by omega) a b vp u = p u at hp
  rw [hp, norm_sub_rev] at hi
  calc
    ‖f u - lobattoInterpolate (by omega) a b vf u‖ ≤
        ‖f u - p u‖ + ‖p u - lobattoInterpolate (by omega) a b vf u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + 2 * N * ε := add_le_add (happrox u hu) hi
    _ = (1 + 2 * N) * ε := by ring

/-- A dimension-free error bound from an explicit degree-`N` vector polynomial.
The approximation hypothesis is explicit; it is not asserted to follow from
analyticity in this theorem. Source node count is `J = N + 1`. -/
theorem norm_lobattoInterpolate_error_le_of_polynomial (hN : 0 < N) {a b u : ℝ}
    (hab : a < b) (hu : u ∈ Set.Icc a b) (f : ℝ → E) (c : Fin (N + 1) → E)
    {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ Set.Icc a b, ‖f t - vectorPolynomialEval c t‖ ≤ ε) :
    ‖f u - lobattoInterpolate (by omega : 2 ≤ N + 1) a b
      (fun j => f (lobattoNode (N + 1) (by omega) a b j)) u‖ ≤ (1 + 2 * N) * ε :=
  norm_lobattoInterpolate_sub_le_of_reproduced hN hab hu f (vectorPolynomialEval c)
    (lobattoInterpolate_vectorPolynomialEval hN hab c u) hε happrox

end SqrtDiffusion.Predictor
