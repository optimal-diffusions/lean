import SqrtDiffusion.Predictor.ChebyshevCoefficients
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact finite-sum integration of a Lobatto panel

The primitive is computed by integrating the coefficients of each actual
Lagrange cardinal polynomial. No existence assumption or integration oracle
is used. Completeness is needed only to identify this finite sum with the
Bochner interval integral.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace SqrtDiffusion.Predictor

variable {J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficientwise polynomial antiderivative with constant coefficient zero. -/
def coefficientPrimitive (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ n ∈ p.support, monomial (n + 1) (p.coeff n / (n + 1 : ℕ))

@[simp]
theorem derivative_coefficientPrimitive (p : Polynomial ℝ) :
    (coefficientPrimitive p).derivative = p := by
  unfold coefficientPrimitive
  rw [derivative_sum]
  simp only [derivative_monomial, Nat.add_sub_cancel]
  conv_rhs => rw [p.as_sum_support]
  apply Finset.sum_congr rfl
  intro n _
  rw [div_mul_cancel₀ _ (by positivity : (↑(n + 1) : ℝ) ≠ 0)]

/-- A concrete scalar polynomial primitive based at `a`. -/
def basedPolynomialPrimitive (a : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  coefficientPrimitive p - C ((coefficientPrimitive p).eval a)

@[simp]
theorem basedPolynomialPrimitive_eval_self (a : ℝ) (p : Polynomial ℝ) :
    (basedPolynomialPrimitive a p).eval a = 0 := by
  simp [basedPolynomialPrimitive]

@[simp]
theorem derivative_basedPolynomialPrimitive (a : ℝ) (p : Polynomial ℝ) :
    (basedPolynomialPrimitive a p).derivative = p := by
  simp [basedPolynomialPrimitive]

theorem hasDerivAt_basedPolynomialPrimitive (a u : ℝ) (p : Polynomial ℝ) :
    HasDerivAt (fun x => (basedPolynomialPrimitive a p).eval x) (p.eval u) u := by
  simpa only [derivative_basedPolynomialPrimitive] using
    (basedPolynomialPrimitive a p).hasDerivAt u

theorem basedPolynomialPrimitive_degree_le (a : ℝ) (p : Polynomial ℝ)
    (hp : p.degree < (J : WithBot ℕ)) :
    (basedPolynomialPrimitive a p).degree ≤ (J : WithBot ℕ) := by
  apply (degree_sub_le _ _).trans
  apply max_le
  · apply (degree_sum_le _ _).trans
    apply Finset.sup_le
    intro n hn
    apply (degree_monomial_le _ _).trans
    have hnJ : (n : WithBot ℕ) < (J : WithBot ℕ) :=
      (le_degree_of_mem_supp n hn).trans_lt hp
    exact_mod_cast Nat.add_one_le_iff.mpr (WithBot.coe_lt_coe.mp hnJ)
  · exact degree_C_le.trans (by exact_mod_cast Nat.zero_le J)

/-- Exact integrated interpolation, evaluated by a finite sum of scalar polynomials. -/
def integratedLobatto (hJ : 2 ≤ J) (a b : ℝ) (v : Fin J → E) (u : ℝ) : E :=
  ∑ j, (basedPolynomialPrimitive a
    (Lagrange.basis Finset.univ (lobattoNode J hJ a b) j)).eval u • v j

@[simp]
theorem integratedLobatto_self (hJ : 2 ≤ J) (a b : ℝ) (v : Fin J → E) :
    integratedLobatto hJ a b v a = 0 := by
  simp [integratedLobatto]

theorem hasDerivAt_integratedLobatto (hJ : 2 ≤ J) (a b : ℝ)
    (v : Fin J → E) (u : ℝ) :
    HasDerivAt (integratedLobatto hJ a b v) (lobattoInterpolate hJ a b v u) u := by
  unfold integratedLobatto lobattoInterpolate vectorInterpolate lagrangeWeight
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (hasDerivAt_basedPolynomialPrimitive a u
        (Lagrange.basis Finset.univ (lobattoNode J hJ a b) j)).smul_const (v j))

theorem continuous_integratedLobatto (hJ : 2 ≤ J) (a b : ℝ) (v : Fin J → E) :
    Continuous (integratedLobatto hJ a b v) :=
  continuous_iff_continuousAt.mpr fun u =>
    (hasDerivAt_integratedLobatto hJ a b v u).continuousAt

theorem continuous_lobattoInterpolate (hJ : 2 ≤ J) (a b : ℝ) (v : Fin J → E) :
    Continuous (lobattoInterpolate hJ a b v) := by
  unfold lobattoInterpolate vectorInterpolate lagrangeWeight
  exact continuous_finsetSum _ fun j _ => (Polynomial.differentiable _).continuous.smul continuous_const

/-- Every real linear coordinate of the integrated panel has this explicit polynomial. -/
def integratedLobattoCoordinatePolynomial (hJ : 2 ≤ J) (a b : ℝ)
    (v : Fin J → E) (ℓ : E →ₗ[ℝ] ℝ) : Polynomial ℝ :=
  ∑ j, ℓ (v j) • basedPolynomialPrimitive a
    (Lagrange.basis Finset.univ (lobattoNode J hJ a b) j)

theorem integratedLobattoCoordinatePolynomial_eval (hJ : 2 ≤ J) (a b : ℝ)
    (v : Fin J → E) (ℓ : E →ₗ[ℝ] ℝ) (u : ℝ) :
    (integratedLobattoCoordinatePolynomial hJ a b v ℓ).eval u =
      ℓ (integratedLobatto hJ a b v u) := by
  simp [integratedLobattoCoordinatePolynomial, integratedLobatto,
    eval_finsetSum, map_sum, mul_comm]

theorem integratedLobattoCoordinatePolynomial_degree_le (hJ : 2 ≤ J)
    {a b : ℝ} (hab : a < b) (v : Fin J → E) (ℓ : E →ₗ[ℝ] ℝ) :
    (integratedLobattoCoordinatePolynomial hJ a b v ℓ).degree ≤ (J : WithBot ℕ) := by
  apply (degree_sum_le _ _).trans
  apply Finset.sup_le
  intro j _
  apply (degree_smul_le _ _).trans
  apply basedPolynomialPrimitive_degree_le
  rw [Lagrange.degree_basis (lobattoNode_injective hJ a b hab).injOn (Finset.mem_univ j)]
  simp only [Finset.card_univ, Fintype.card_fin]
  exact_mod_cast Nat.sub_lt (by omega : 0 < J) (by omega : 0 < 1)

/-- The computed finite sum equals the actual interval integral, at every real endpoint. -/
theorem integratedLobatto_eq_integral [CompleteSpace E] (hJ : 2 ≤ J)
    (a b : ℝ) (v : Fin J → E) (u : ℝ) :
    integratedLobatto hJ a b v u = ∫ x in a..u, lobattoInterpolate hJ a b v x := by
  symm
  simpa only [integratedLobatto_self, sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_integratedLobatto hJ a b v x)
      ((continuous_lobattoInterpolate hJ a b v).intervalIntegrable a u)

/-- The same exact coefficient integration applied to the stored Chebyshev expansion. -/
def integratedChebyshev {N : ℕ} (a b : ℝ) (c : Fin (N + 1) → E) (u : ℝ) : E :=
  ∑ r : Fin (N + 1), (basedPolynomialPrimitive a
    ((Chebyshev.T ℝ (r : ℕ)).comp (panelCoordinatePolynomial a b))).eval u • c r

@[simp]
theorem integratedChebyshev_self {N : ℕ} (a b : ℝ) (c : Fin (N + 1) → E) :
    integratedChebyshev a b c a = 0 := by
  simp [integratedChebyshev]

theorem hasDerivAt_integratedChebyshev {N : ℕ} (a b : ℝ)
    (c : Fin (N + 1) → E) (u : ℝ) :
    HasDerivAt (integratedChebyshev a b c) (chebyshevReconstruct a b c u) u := by
  unfold integratedChebyshev chebyshevReconstruct
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun (r : Fin (N + 1)) _ =>
    (hasDerivAt_basedPolynomialPrimitive a u
      ((Chebyshev.T ℝ (r : ℕ)).comp (panelCoordinatePolynomial a b))).smul_const (c r))
    using 1
  simp only [eval_comp, panelCoordinatePolynomial_eval]

/-- Integrating the actual DCT-I reconstruction gives exactly the same finite-sum panel. -/
theorem integratedLobatto_eq_integratedChebyshev {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a < b) (v : Fin (N + 1) → E) (u : ℝ) :
    integratedLobatto (by omega : 2 ≤ N + 1) a b v u =
      integratedChebyshev a b (lobattoChebyshevCoefficient N v) u := by
  have hd (x : ℝ) : HasDerivAt (fun y =>
      integratedLobatto (by omega : 2 ≤ N + 1) a b v y -
        integratedChebyshev a b (lobattoChebyshevCoefficient N v) y) 0 x := by
    simpa only [lobattoInterpolate_eq_chebyshev hN hab, sub_self] using
      (hasDerivAt_integratedLobatto (by omega) a b v x).fun_sub
        (hasDerivAt_integratedChebyshev a b (lobattoChebyshevCoefficient N v) x)
  have heq := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) u a
  simpa only [integratedLobatto_self, integratedChebyshev_self, sub_self,
    sub_eq_zero] using heq

end SqrtDiffusion.Predictor
