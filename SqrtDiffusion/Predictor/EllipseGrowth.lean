import SqrtDiffusion.Predictor.BernsteinEllipse
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Growth of polynomials on Bernstein ellipses

Two deterministic growth facts for the affine Bernstein ellipses of
`SqrtDiffusion.Predictor.BernsteinEllipse`:

* `norm_eval_T_le`: `‖T_r(z)‖ ≤ ρ^r` for complex Chebyshev polynomials on `E_ρ([-1,1])`,
  from the exact formula `T_r((w + w⁻¹)/2) = (w^r + w^{-r})/2`;
* `bernstein_inequality_unit` and its panel/vector-valued forms: **Bernstein's
  inequality** `sup_{E_ρ(I)} ‖q‖ ≤ ρ^n sup_I ‖q‖` for polynomials of degree at most `n`.

The proof of the Bernstein inequality is the classical one. For
`P(v) = v^n q((v + v⁻¹)/2)`, which is a polynomial in `v`, the maximum modulus principle
on the unit disk gives `‖P(v)‖ ≤ sup_I ‖q‖` for `‖v‖ ≤ 1`, since on `‖v‖ = 1` the
Joukowski image is the real point `Re v ∈ [-1,1]`. Evaluating at `v = w⁻¹` gives the
bound on `E_ρ`.

Vector-valued polynomials are handled by Hahn–Banach over `ℂ`: the codomain is a
complex normed space `E` and the hypothesis is that every continuous `ℂ`-linear functional
of the function is a scalar polynomial of degree at most `n`. A real vector (for example
in `ℝ^d`) is treated through the complexification `ℂ^d`, with the same Euclidean norm.
-/

noncomputable section

open Polynomial

namespace SqrtDiffusion.Predictor

/-! ### Chebyshev polynomials on the ellipse -/

/-- The exact Joukowski formula for complex Chebyshev polynomials. -/
theorem eval_T_joukowski (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (Chebyshev.T ℂ (n : ℤ)).eval (joukowski w) = (w ^ n + (w⁻¹) ^ n) / 2 := by
  have key : ∀ n : ℕ,
      (Chebyshev.T ℂ (n : ℤ)).eval (joukowski w) = (w ^ n + (w⁻¹) ^ n) / 2 ∧
      (Chebyshev.T ℂ ((n + 1 : ℕ) : ℤ)).eval (joukowski w) =
        (w ^ (n + 1) + (w⁻¹) ^ (n + 1)) / 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp [joukowski]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := Chebyshev.T_add_two ℂ (n : ℤ)
      have h' : Chebyshev.T ℂ ((n + 1 + 1 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℂ ((n + 1 : ℕ) : ℤ) - Chebyshev.T ℂ (n : ℤ) := by
        push_cast
        exact h
      rw [h']
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
      rw [ih.1, ih.2]
      have hu : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
      unfold joukowski
      generalize w⁻¹ = u at hu ⊢
      linear_combination ((u ^ n + w ^ n) / 2) * hu
  exact (key n).1

/-- **`|T_r| ≤ ρ^r` on the filled Bernstein ellipse of `[-1, 1]`.** -/
theorem norm_eval_T_le {ρ : ℝ} {z : ℂ} (hz : z ∈ bernsteinEllipse ρ) (r : ℕ) :
    ‖(Chebyshev.T ℂ (r : ℤ)).eval z‖ ≤ ρ ^ r := by
  obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hz
  have hw : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [eval_T_joukowski r hw]
  have hinv : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
  calc ‖(w ^ r + (w⁻¹) ^ r) / 2‖ = ‖w ^ r + (w⁻¹) ^ r‖ / 2 := by
        rw [norm_div]; simp
    _ ≤ (‖w‖ ^ r + 1) / 2 := by
        have : ‖w ^ r + (w⁻¹) ^ r‖ ≤ ‖w‖ ^ r + 1 := by
          refine (norm_add_le _ _).trans (add_le_add (by rw [norm_pow]) ?_)
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hinv
        linarith
    _ ≤ ‖w‖ ^ r := by
        have : 1 ≤ ‖w‖ ^ r := one_le_pow₀ h1
        linarith
    _ ≤ ρ ^ r := pow_le_pow_left₀ hn.le h2 r

/-- `|T_r| ≤ ρ^r` on `E_ρ([a, b])`, in the panel coordinate. -/
theorem norm_eval_T_panelCoordinateC_le {a b : ℝ} (hab : a < b) {ρ : ℝ}
    {u : ℂ} (hu : u ∈ panelEllipse a b ρ) (r : ℕ) :
    ‖(Chebyshev.T ℂ (r : ℤ)).eval (panelCoordinateC a b u)‖ ≤ ρ ^ r :=
  norm_eval_T_le (panelCoordinateC_mem_bernsteinEllipse hab hu) r

/-! ### Bernstein's inequality -/

/-- The polynomial `v ↦ v^n q((v + v⁻¹)/2)` of the proof, written without `v⁻¹`. -/
private def bernsteinAux (n : ℕ) (q : Polynomial ℂ) (v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), q.coeff k * (v ^ (n - k) * ((v ^ 2 + 1) / 2) ^ k)

private theorem bernsteinAux_eq {n : ℕ} {q : Polynomial ℂ} (hq : q.natDegree ≤ n) {v : ℂ}
    (hv : v ≠ 0) : bernsteinAux n q v = v ^ n * q.eval (joukowski v) := by
  rw [Polynomial.eval_eq_sum_range' (n := n + 1) (by omega), Finset.mul_sum]
  unfold bernsteinAux
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  have hJ : joukowski v = ((v ^ 2 + 1) / 2) / v := by
    unfold joukowski; field_simp
  have hJk : joukowski v ^ k * v ^ k = ((v ^ 2 + 1) / 2) ^ k := by
    rw [← mul_pow, hJ, div_mul_cancel₀ _ hv]
  rw [show v ^ n = v ^ (n - k) * v ^ k by rw [← pow_add, Nat.sub_add_cancel hk']]
  linear_combination (-(q.coeff k * v ^ (n - k))) * hJk

private theorem bernsteinAux_differentiable (n : ℕ) (q : Polynomial ℂ) :
    Differentiable ℂ (bernsteinAux n q) := by
  unfold bernsteinAux
  fun_prop

private theorem joukowski_of_norm_eq_one {v : ℂ} (hv : ‖v‖ = 1) :
    joukowski v = ((v.re : ℝ) : ℂ) := by
  have h1 : v * (starRingEnd ℂ) v = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; simp
  have hinv : v⁻¹ = (starRingEnd ℂ) v := inv_eq_of_mul_eq_one_right h1
  rw [joukowski, hinv, Complex.add_conj]
  push_cast
  ring

/-- **Bernstein's inequality on `E_ρ([-1,1])`.** If a complex polynomial `q` of degree at
most `n` satisfies `‖q(x)‖ ≤ M` for all `x ∈ [-1,1]`, then `‖q(z)‖ ≤ ρ^n M` on the filled
Bernstein ellipse `E_ρ([-1,1])`, `ρ ≥ 1`. -/
theorem bernstein_inequality_unit {n : ℕ} {q : Polynomial ℂ} (hq : q.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → ‖q.eval (x : ℂ)‖ ≤ M) {ρ : ℝ}
    {z : ℂ} (hz : z ∈ bernsteinEllipse ρ) : ‖q.eval z‖ ≤ ρ ^ n * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hdisk : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖bernsteinAux n q v‖ ≤ M := by
    intro v hv
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
      Metric.isBounded_ball (bernsteinAux_differentiable n q).diffContOnCl ?_ ?_
    · intro v hv'
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hv'
      have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hv']; norm_num)
      rw [bernsteinAux_eq hq hv0, norm_mul, norm_pow, hv', one_pow, one_mul,
        joukowski_of_norm_eq_one hv']
      refine hM v.re ⟨?_, ?_⟩
      · have := Complex.abs_re_le_norm v
        rw [hv'] at this
        linarith [abs_le.mp this]
      · have := Complex.abs_re_le_norm v
        rw [hv'] at this
        linarith [abs_le.mp this]
    · rw [closure_ball _ one_ne_zero]
      simpa using hv
  obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hz
  have hw : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hinv : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
  have hb := hdisk w⁻¹ hinv
  rw [bernsteinAux_eq hq (inv_ne_zero hw), joukowski_inv, norm_mul, norm_pow, norm_inv] at hb
  have hpos : 0 < (‖w‖⁻¹) ^ n := by positivity
  have : ‖q.eval (joukowski w)‖ ≤ ‖w‖ ^ n * M := by
    have h3 : (‖w‖⁻¹) ^ n * ‖q.eval (joukowski w)‖ ≤ M := hb
    rw [inv_pow] at h3
    have h4 : ‖q.eval (joukowski w)‖ ≤ ‖w‖ ^ n * M := by
      have := (inv_mul_le_iff₀ (pow_pos hn n)).mp h3
      linarith
    exact h4
  exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le h2 n) hM0)

/-- **Bernstein's inequality on `E_ρ([a, b])`.** A complex polynomial of degree at most `n`
that is bounded by `M` on the real interval `[a, b]` is bounded by `ρ^n M` on the filled
Bernstein ellipse `E_ρ([a, b])` (manuscript `eq:bernstein-polynomial-growth`). -/
theorem bernstein_inequality_panel {a b : ℝ} (hab : a < b) {n : ℕ} {q : Polynomial ℂ}
    (hq : q.natDegree ≤ n) {M : ℝ} (hM : ∀ x : ℝ, x ∈ Set.Icc a b → ‖q.eval (x : ℂ)‖ ≤ M)
    {ρ : ℝ} {u : ℂ} (hu : u ∈ panelEllipse a b ρ) : ‖q.eval u‖ ≤ ρ ^ n * M := by
  let ℓ : Polynomial ℂ := C (((a + b : ℝ) : ℂ) / 2) + C (((b - a : ℝ) : ℂ) / 2) * X
  have hℓ : ∀ ζ : ℂ, ℓ.eval ζ = panelPoint a b ζ := by
    intro ζ; simp [ℓ, panelPoint]
  have hdeg : (q.comp ℓ).natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    have : ℓ.natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_mul_le.trans (by simp)
    exact (Nat.mul_le_mul hq this).trans (by omega)
  have hM' : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → ‖(q.comp ℓ).eval (x : ℂ)‖ ≤ M := by
    intro x hx
    rw [eval_comp, hℓ]
    have hreal : panelPoint a b (x : ℂ) = (((a + b) / 2 + (b - a) / 2 * x : ℝ) : ℂ) := by
      simp [panelPoint]
    rw [hreal]
    apply hM
    constructor <;> nlinarith [hx.1, hx.2, sub_pos.mpr hab]
  obtain ⟨ζ, hζ, rfl⟩ := hu
  have := bernstein_inequality_unit hdeg hM' hζ
  rwa [eval_comp, hℓ] at this

/-- **Vector-valued Bernstein inequality.** Let `E` be a complex normed space and
`F : ℂ → E` a function such that every continuous `ℂ`-linear functional of `F` is a complex
polynomial of degree at most `n`. If `‖F x‖ ≤ M` on the real interval `[a, b]`, then
`‖F u‖ ≤ ρ^n M` on `E_ρ([a, b])`. -/
theorem bernstein_inequality_panel_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} (hab : a < b) {n : ℕ} (F : ℂ → E)
    (hF : ∀ φ : StrongDual ℂ E, ∃ q : Polynomial ℂ, q.natDegree ≤ n ∧ ∀ z, φ (F z) = q.eval z)
    {M : ℝ} (hM : ∀ x : ℝ, x ∈ Set.Icc a b → ‖F (x : ℂ)‖ ≤ M) {ρ : ℝ} {u : ℂ}
    (hu : u ∈ panelEllipse a b ρ) : ‖F u‖ ≤ ρ ^ n * M := by
  obtain ⟨φ, hφ1, hφ⟩ := exists_dual_vector'' ℂ (F u)
  obtain ⟨q, hq, hqφ⟩ := hF φ
  have hM' : ∀ x : ℝ, x ∈ Set.Icc a b → ‖q.eval (x : ℂ)‖ ≤ M := by
    intro x hx
    rw [← hqφ]
    calc ‖φ (F x)‖ ≤ ‖φ‖ * ‖F x‖ := φ.le_opNorm _
      _ ≤ 1 * ‖F x‖ := mul_le_mul_of_nonneg_right hφ1 (norm_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hM x hx
  have := bernstein_inequality_panel hab hq hM' hu
  rw [← hqφ, hφ] at this
  simpa using this

/-- The complex evaluation of an explicit vector polynomial with coefficients `c_0, …, c_n`. -/
def vectorPolynomialEvalC {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : Fin (n + 1) → E) (z : ℂ) : E :=
  ∑ r : Fin (n + 1), z ^ (r : ℕ) • c r

/-- Every `ℂ`-linear functional of an explicit vector polynomial of degree at most `n` is a
complex polynomial of degree at most `n`. -/
theorem exists_polynomial_vectorPolynomialEvalC {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (c : Fin (n + 1) → E) (φ : StrongDual ℂ E) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ n ∧ ∀ z, φ (vectorPolynomialEvalC c z) = q.eval z := by
  refine ⟨∑ r : Fin (n + 1), C (φ (c r)) * X ^ (r : ℕ), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.lt_succ_iff.mp r.isLt
  · intro z
    simp only [vectorPolynomialEvalC, map_sum, map_smul, smul_eq_mul, eval_finsetSum, eval_mul,
      eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- **Bernstein's inequality for explicit vector polynomials** (manuscript
`eq:bernstein-polynomial-growth`, vector-valued form): if `‖q(x)‖ ≤ M` for real
`x ∈ [a, b]` and `q` has degree at most `n`, then `‖q(u)‖ ≤ ρ^n M` on `E_ρ([a, b])`. -/
theorem bernstein_inequality_vectorPolynomial {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a b : ℝ} (hab : a < b) (c : Fin (n + 1) → E) {M : ℝ}
    (hM : ∀ x : ℝ, x ∈ Set.Icc a b → ‖vectorPolynomialEvalC c (x : ℂ)‖ ≤ M) {ρ : ℝ} {u : ℂ}
    (hu : u ∈ panelEllipse a b ρ) : ‖vectorPolynomialEvalC c u‖ ≤ ρ ^ n * M :=
  bernstein_inequality_panel_vector hab _ (exists_polynomial_vectorPolynomialEvalC c) hM hu

end SqrtDiffusion.Predictor
