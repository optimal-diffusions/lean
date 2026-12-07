import SqrtDiffusion.Predictor.InterpolationError
import SqrtDiffusion.Predictor.SquareSpacedCardinalBounds

/-! # Uniform forward interpolation at square-spaced causal nodes

This is the dimension- and order-independent part of the square-interpolation
lemma in the Stable causal interpolation appendix. It uses the repository's
actual vector Lagrange operator and exact polynomial reproduction. -/
noncomputable section

namespace SqrtDiffusion.Predictor.SquareSpaced
open Finset
open scoped BigOperators

def node {r : ℕ} (j : Fin (r+1)) : ℝ := -((j.val : ℝ)^2)

theorem node_injective (r : ℕ) : Function.Injective (@node r) := by
  intro j k h
  apply Fin.ext
  unfold node at h
  have hj : 0 ≤ (j.val : ℝ) := by positivity
  have hk : 0 ≤ (k.val : ℝ) := by positivity
  have hab : (j.val : ℝ) = k.val := by
    rcases lt_trichotomy (j.val : ℝ) k.val with hl | he | hg
    · nlinarith [mul_pos (show 0 < (k.val : ℝ) - j.val by linarith)
        (show 0 < (k.val : ℝ) + j.val by linarith)]
    · exact he
    · nlinarith [mul_pos (show 0 < (j.val : ℝ) - k.val by linarith)
        (show 0 < (j.val : ℝ) + k.val by linarith)]
  exact_mod_cast hab

private theorem fin_erase_prod {M : Type*} [CommMonoid M] {N : ℕ}
    (f : ℕ → M) (j : Fin N) :
    (∏ k ∈ (Finset.univ : Finset (Fin N)).erase j, f k.val) =
      ∏ k ∈ (range N).erase j.val, f k := by
  classical
  have h₁ : (Finset.univ : Finset (Fin N)).erase j =
      Finset.univ.filter (fun k : Fin N => k.val ≠ j.val) := by
    ext k
    simp [Fin.ext_iff]
  have h₂ : (range N).erase j.val = (range N).filter (fun k : ℕ => k ≠ j.val) := by
    ext k
    simp [and_comm]
  rw [h₁, h₂, prod_filter, prod_filter]
  exact Fin.prod_univ_eq_prod_range (fun k => if k ≠ j.val then f k else 1) N

private theorem prod_div_real {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∏ k ∈ s, a k / b k) = (∏ k ∈ s, a k) / (∏ k ∈ s, b k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk, prod_insert hk, ih, div_mul_div_comm]

theorem abs_weight_eq {r : ℕ} (j : Fin (r+1)) (θ : ℝ) (hθ : 0 ≤ θ) :
    |lagrangeWeight node j θ| = num r j.val θ / den r j.val := by
  unfold lagrangeWeight Lagrange.basis
  rw [Polynomial.eval_prod]
  rw [show |∏ k ∈ (Finset.univ : Finset (Fin (r+1))).erase j,
      Polynomial.eval θ (Lagrange.basisDivisor (node j) (node k))| =
      ∏ k ∈ (Finset.univ : Finset (Fin (r+1))).erase j,
        |Polynomial.eval θ (Lagrange.basisDivisor (node j) (node k))|
      from map_prod (absHom.toMonoidHom : ℝ →* ℝ) _ _]
  have he (k : Fin (r+1)) :
      |Polynomial.eval θ (Lagrange.basisDivisor (node j) (node k))| =
      (θ+(k.val : ℝ)^2) / |(k.val : ℝ)^2 - (j.val : ℝ)^2| := by
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, node, abs_mul, abs_inv, sub_neg_eq_add]
    rw [abs_of_nonneg (by positivity : 0 ≤ θ+(k.val : ℝ)^2), div_eq_mul_inv, mul_comm]
    rw [show -(j.val : ℝ)^2+(k.val : ℝ)^2 = (k.val : ℝ)^2-(j.val : ℝ)^2 by ring]
  simp only [he]
  rw [prod_div_real, fin_erase_prod (fun k => θ+(k : ℝ)^2) j,
    fin_erase_prod (fun k => |(k : ℝ)^2 - (j.val : ℝ)^2|) j]
  rfl

theorem factor_le_twenty (r : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    lagrangeFactor (@node r) θ ≤ 20 := by
  unfold lagrangeFactor
  rw [Fin.sum_univ_succ]
  have hzero : |lagrangeWeight node (0 : Fin (r+1)) θ| ≤ 4 := by
    rw [abs_weight_eq _ _ hθ0]
    exact weight_zero_bound r θ hθ0 hθ1
  have hs : (∑ j : Fin r, |lagrangeWeight node j.succ θ|) ≤ 16 := by
    calc
      _ ≤ ∑ j : Fin r, 8 / (j.succ.val : ℝ)^2 := by
        apply sum_le_sum
        intro j _
        rw [abs_weight_eq _ _ hθ0]
        exact weight_pos_bound r j.succ.val (Nat.succ_pos _) (Nat.succ_le_of_lt j.isLt) θ hθ0 hθ1
      _ = 8 * (∑ k ∈ range r, (((k : ℝ)+1)^2)⁻¹) := by
        rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      _ ≤ _ := by linarith [sum_inv_sq_le_two r]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev interpolate {r : ℕ} (y : Fin (r+1) → E) (θ : ℝ) : E :=
  vectorInterpolate node y θ

theorem norm_interpolate_le {r : ℕ} (y : Fin (r+1) → E) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖interpolate y θ‖ ≤ 20 * ‖y‖ :=
  (norm_vectorInterpolate_le node y θ).trans
    (mul_le_mul_of_nonneg_right (factor_le_twenty r θ hθ0 hθ1) (norm_nonneg _))

/-- Pointwise bound for every polynomial approximant on the full stencil interval.
Taking the infimum over approximants yields the manuscript's best-error bound. -/
theorem norm_interpolate_error_le_of_polynomial {r : ℕ} (g : ℝ → E)
    (c : Fin (r+1) → E) {ε θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (happrox : ∀ x ∈ Set.Icc (-((r : ℝ)^2)) 1,
      ‖g x - vectorPolynomialEval c x‖ ≤ ε) :
    ‖interpolate (fun j => g (@node r j)) θ - g θ‖ ≤ 21 * ε := by
  let p := vectorPolynomialEval c
  let y : Fin (r+1) → E := fun j => g (node j)
  let z : Fin (r+1) → E := fun j => p (node j)
  have hnodes (j : Fin (r+1)) : @node r j ∈ Set.Icc (-((r : ℝ)^2)) 1 := by
    unfold node
    have hj : (j.val : ℝ) ≤ r := by exact_mod_cast (show j.val ≤ r by have := j.isLt; omega)
    refine ⟨?_, ?_⟩
    · have hm : 0 ≤ (r : ℝ)-j.val := sub_nonneg.mpr hj
      have hp : 0 ≤ (r : ℝ)+j.val := by positivity
      nlinarith [mul_nonneg hm hp]
    · nlinarith [sq_nonneg (j.val : ℝ)]
  have hθ : θ ∈ Set.Icc (-((r : ℝ)^2)) 1 := ⟨by nlinarith, hθ1⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (happrox θ hθ)
  have hdata : ∀ j : Fin (r+1), ‖(y-z) j‖ ≤ ε := fun j => happrox _ (hnodes j)
  have hp' : vectorInterpolate (@node r) z θ = p θ :=
    vectorInterpolate_vectorPolynomialEval node (node_injective r) c θ
  have hsub : vectorInterpolate (@node r) y θ - vectorInterpolate node z θ =
      vectorInterpolate node (y-z) θ := by
    simp [vectorInterpolate, smul_sub, Finset.sum_sub_distrib]
  have hfit : ‖vectorInterpolate (@node r) (y-z) θ‖ ≤ 20 * ε :=
    (norm_vectorInterpolate_le_of_le node (y-z) θ ε hdata).trans
      (mul_le_mul_of_nonneg_right (factor_le_twenty r θ hθ0 hθ1) hε)
  change ‖vectorInterpolate (@node r) y θ - g θ‖ ≤ 21*ε
  calc
    _ = ‖(vectorInterpolate (@node r) y θ - p θ) + (p θ - g θ)‖ := by abel_nf
    _ ≤ ‖vectorInterpolate (@node r) y θ - p θ‖ + ‖p θ - g θ‖ := norm_add_le _ _
    _ ≤ 20*ε + ε := by
      rw [← hp', hsub, hp', norm_sub_rev (p θ) (g θ)]
      exact add_le_add hfit (happrox θ hθ)
    _ = _ := by ring

end SqrtDiffusion.Predictor.SquareSpaced
