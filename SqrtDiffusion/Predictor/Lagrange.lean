import SqrtDiffusion.Predictor.Lobatto
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Finite-sum vector interpolation

The actual vector interpolant is a finite sum of Mathlib's scalar Lagrange
basis evaluations. Its norm estimate is dimension-free. Coordinate polynomials
are obtained by applying any real linear functional to the nodal data.
-/

noncomputable section

open scoped BigOperators

namespace SqrtDiffusion.Predictor

variable {J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar cardinal coefficient at an evaluation point. -/
def lagrangeWeight (x : Fin J → ℝ) (j : Fin J) (u : ℝ) : ℝ :=
  (Lagrange.basis Finset.univ x j).eval u

/-- The computed vector interpolant, stored through its finite nodal array. -/
def vectorInterpolate (x : Fin J → ℝ) (v : Fin J → E) (u : ℝ) : E :=
  ∑ j, lagrangeWeight x j u • v j

theorem lagrangeWeight_at_node (x : Fin J → ℝ) (hx : Function.Injective x)
    (i j : Fin J) : lagrangeWeight x i (x j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp [lagrangeWeight, Lagrange.eval_basis_self hx.injOn]
  · simp [lagrangeWeight, hij, Lagrange.eval_basis_of_ne hij]

@[simp]
theorem vectorInterpolate_at_node (x : Fin J → ℝ) (hx : Function.Injective x)
    (v : Fin J → E) (j : Fin J) : vectorInterpolate x v (x j) = v j := by
  simp [vectorInterpolate, lagrangeWeight_at_node x hx]

theorem vectorInterpolate_add (x : Fin J → ℝ) (v w : Fin J → E) (u : ℝ) :
    vectorInterpolate x (v + w) u = vectorInterpolate x v u + vectorInterpolate x w u := by
  simp [vectorInterpolate, smul_add, Finset.sum_add_distrib]

theorem vectorInterpolate_smul (x : Fin J → ℝ) (c : ℝ) (v : Fin J → E) (u : ℝ) :
    vectorInterpolate x (c • v) u = c • vectorInterpolate x v u := by
  simp [vectorInterpolate, Finset.smul_sum, smul_smul, mul_comm]

/-- Linearity concerns the actual finite-sum map, rather than postulated values. -/
def vectorInterpolateLinear (x : Fin J → ℝ) : (Fin J → E) →ₗ[ℝ] (ℝ → E) where
  toFun := vectorInterpolate x
  map_add' v w := funext (vectorInterpolate_add x v w)
  map_smul' c v := funext (vectorInterpolate_smul x c v)

theorem sum_lagrangeWeight (hJ : 0 < J) (x : Fin J → ℝ)
    (hx : Function.Injective x) (u : ℝ) : ∑ j, lagrangeWeight x j u = 1 := by
  have hp := Lagrange.sum_basis hx.injOn
    (show (Finset.univ : Finset (Fin J)).Nonempty from ⟨⟨0, hJ⟩, Finset.mem_univ _⟩)
  simpa only [lagrangeWeight, Polynomial.eval_finsetSum, Polynomial.eval_one] using
    congrArg (fun p : Polynomial ℝ => p.eval u) hp

theorem vectorInterpolate_const (hJ : 0 < J) (x : Fin J → ℝ)
    (hx : Function.Injective x) (v : E) (u : ℝ) :
    vectorInterpolate x (fun _ => v) u = v := by
  rw [vectorInterpolate, ← Finset.sum_smul, sum_lagrangeWeight hJ x hx, one_smul]

/-- The pointwise scalar Lebesgue factor; no asymptotic bound is asserted here. -/
def lagrangeFactor (x : Fin J → ℝ) (u : ℝ) : ℝ :=
  ∑ j, |lagrangeWeight x j u|

theorem norm_vectorInterpolate_le_of_le (x : Fin J → ℝ) (v : Fin J → E)
    (u M : ℝ) (hv : ∀ j, ‖v j‖ ≤ M) :
    ‖vectorInterpolate x v u‖ ≤ lagrangeFactor x u * M := by
  calc
    ‖vectorInterpolate x v u‖ ≤ ∑ j, ‖lagrangeWeight x j u • v j‖ :=
      norm_sum_le _ _
    _ = ∑ j, |lagrangeWeight x j u| * ‖v j‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, |lagrangeWeight x j u| * M :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = lagrangeFactor x u * M := by rw [lagrangeFactor, Finset.sum_mul]

/-- `‖v‖` is the finite maximum of the nodal norms, with no dimension factor. -/
theorem norm_vectorInterpolate_le (x : Fin J → ℝ) (v : Fin J → E) (u : ℝ) :
    ‖vectorInterpolate x v u‖ ≤ lagrangeFactor x u * ‖v‖ :=
  norm_vectorInterpolate_le_of_le x v u ‖v‖ (norm_le_pi_norm v)

theorem norm_vectorInterpolate_le_max (x : Fin J → ℝ) (v : Fin J → E) (u : ℝ) :
    ‖vectorInterpolate x v u‖ ≤ lagrangeFactor x u *
      (↑(Finset.univ.sup fun j => ‖v j‖₊) : ℝ) := by
  simpa only [Pi.norm_def] using norm_vectorInterpolate_le x v u

/-- Every linear coordinate of the actual interpolant is represented by this polynomial. -/
def coordinatePolynomial (x : Fin J → ℝ) (v : Fin J → E) (ℓ : E →ₗ[ℝ] ℝ) :
    Polynomial ℝ := Lagrange.interpolate Finset.univ x (fun j => ℓ (v j))

theorem coordinatePolynomial_eval (x : Fin J → ℝ) (v : Fin J → E)
    (ℓ : E →ₗ[ℝ] ℝ) (u : ℝ) :
    (coordinatePolynomial x v ℓ).eval u = ℓ (vectorInterpolate x v u) := by
  simp [coordinatePolynomial, Lagrange.interpolate_apply, vectorInterpolate,
    lagrangeWeight, Polynomial.eval_finsetSum, map_sum, mul_comm]

theorem coordinatePolynomial_degree_lt (x : Fin J → ℝ) (hx : Function.Injective x)
    (v : Fin J → E) (ℓ : E →ₗ[ℝ] ℝ) :
    (coordinatePolynomial x v ℓ).degree < (J : WithBot ℕ) := by
  simpa [coordinatePolynomial] using
    Lagrange.degree_interpolate_lt (s := Finset.univ) (fun j => ℓ (v j)) hx.injOn

/-- Interpolation at the concrete ordered Chebyshev–Lobatto nodes. -/
def lobattoInterpolate (hJ : 2 ≤ J) (a b : ℝ) (v : Fin J → E) (u : ℝ) : E :=
  vectorInterpolate (lobattoNode J hJ a b) v u

@[simp]
theorem lobattoInterpolate_at_node (hJ : 2 ≤ J) {a b : ℝ} (hab : a < b)
    (v : Fin J → E) (j : Fin J) :
    lobattoInterpolate hJ a b v (lobattoNode J hJ a b j) = v j :=
  vectorInterpolate_at_node _ (lobattoNode_injective hJ a b hab) v j

/-- The minimum permitted node count computes ordinary linear interpolation. -/
theorem lobattoInterpolate_two {a b : ℝ} (hab : a < b) (v : Fin 2 → E) (u : ℝ) :
    lobattoInterpolate (by omega) a b v u =
      ((b - u) / (b - a)) • v 0 + ((u - a) / (b - a)) • v 1 := by
  have hn0 : lobattoNode 2 (by omega) a b 0 = a :=
    lobattoNode_first (by omega) a b
  have hn1 : lobattoNode 2 (by omega) a b 1 = b := by
    simpa using lobattoNode_last (J := 2) (by omega) a b
  have hleft : (a - b)⁻¹ * (u - b) = (b - u) / (b - a) := by
    field_simp [ne_of_gt (sub_pos.mpr hab), ne_of_lt (sub_neg.mpr hab)]
    ring
  simp [lobattoInterpolate, vectorInterpolate, lagrangeWeight,
    Finset.univ_fin2, Lagrange.basis_pair_left, Lagrange.basis_pair_right,
    Lagrange.basisDivisor, hn0, hn1, hleft, div_eq_mul_inv, mul_comm]

end SqrtDiffusion.Predictor
