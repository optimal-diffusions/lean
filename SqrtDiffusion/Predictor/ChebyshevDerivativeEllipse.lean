import SqrtDiffusion.Predictor.DirectOperatorBounds

/-!
# Derivatives of Chebyshev expansions on Bernstein ellipses

The manuscript's Chebyshev derivative estimate `|T_r'| ≤ r² ρ^r` on `E_ρ([-1,1])`
(`eq:single-panel-interpolation-bounds`), with the exact Joukowski formula for the Chebyshev
polynomials of the second kind, and its consequence for the complex Lobatto interpolant
`lobattoInterpolateC` of analytic data:
`‖∂_u Î v‖_{E_ρ([a,b])} ≤ 108 J³ M / (b - a)` for `ρ ≥ 1.04`, `J = N + 1`.

Everything is elementary: the formula `U_n((w + w⁻¹)/2) = ∑_{k ≤ n} w^{n-k} w^{-k}` is proved
by the same two-step induction as the formula for `T_n` in `EllipseGrowth.lean`, and
`T_n' = n U_{n-1}` is Mathlib's `Polynomial.Chebyshev.T_derivative_eq_U`.
-/

noncomputable section

open Polynomial

namespace SqrtDiffusion.Predictor

/-! ### Chebyshev polynomials of the second kind on the ellipse -/

/-- The complete homogeneous sum `∑_{k ≤ n} w^{n-k} u^k`. -/
def homogeneousSum (w u : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), w ^ (n - k) * u ^ k

theorem homogeneousSum_succ (w u : ℂ) (n : ℕ) :
    homogeneousSum w u (n + 1) = w * homogeneousSum w u n + u ^ (n + 1) := by
  unfold homogeneousSum
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
    ring
  · simp

theorem homogeneousSum_add_two (w u : ℂ) (n : ℕ) :
    homogeneousSum w u (n + 2) =
      (w + u) * homogeneousSum w u (n + 1) - w * u * homogeneousSum w u n := by
  have h1 : homogeneousSum w u (n + 2) = w * homogeneousSum w u (n + 1) + u ^ (n + 2) :=
    homogeneousSum_succ w u (n + 1)
  have h0 := homogeneousSum_succ w u n
  linear_combination h1 - u * h0

/-- The exact Joukowski formula for the complex Chebyshev polynomials of the second kind. -/
theorem eval_U_joukowski (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (Chebyshev.U ℂ (n : ℤ)).eval (joukowski w) = homogeneousSum w w⁻¹ n := by
  have hu : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have key : ∀ n : ℕ,
      (Chebyshev.U ℂ (n : ℤ)).eval (joukowski w) = homogeneousSum w w⁻¹ n ∧
      (Chebyshev.U ℂ ((n + 1 : ℕ) : ℤ)).eval (joukowski w) = homogeneousSum w w⁻¹ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [homogeneousSum], ?_⟩
      simp [homogeneousSum, joukowski, Finset.sum_range_succ]
      ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := Chebyshev.U_add_two ℂ (n : ℤ)
      have h' : Chebyshev.U ℂ ((n + 1 + 1 : ℕ) : ℤ) =
          2 * X * Chebyshev.U ℂ ((n + 1 : ℕ) : ℤ) - Chebyshev.U ℂ (n : ℤ) := by
        push_cast
        exact h
      rw [h']
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
      rw [ih.1, ih.2, show n + 1 + 1 = n + 2 from rfl, homogeneousSum_add_two, hu]
      unfold joukowski
      ring
  exact (key n).1

theorem norm_homogeneousSum_le {w : ℂ} {ρ : ℝ} (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ ρ) (n : ℕ) :
    ‖homogeneousSum w w⁻¹ n‖ ≤ (n + 1) * ρ ^ n := by
  have hinv : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
  have hρ : 1 ≤ ρ := h1.trans h2
  unfold homogeneousSum
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range (n + 1), ‖w ^ (n - k) * w⁻¹ ^ k‖
      ≤ ∑ _k ∈ Finset.range (n + 1), ρ ^ n := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖w‖ ^ (n - k) * ‖w⁻¹‖ ^ k ≤ ρ ^ (n - k) * 1 :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) h2 _)
                (pow_le_one₀ (norm_nonneg _) hinv) (by positivity) (by positivity)
          _ ≤ ρ ^ n := by
              rw [mul_one]; exact pow_le_pow_right₀ hρ (by omega)
    _ = (n + 1) * ρ ^ n := by simp

/-- `|U_n| ≤ (n + 1) ρ^n` on the filled Bernstein ellipse of `[-1, 1]`. -/
theorem norm_eval_U_le {ρ : ℝ} {z : ℂ} (hz : z ∈ bernsteinEllipse ρ) (n : ℕ) :
    ‖(Chebyshev.U ℂ (n : ℤ)).eval z‖ ≤ (n + 1) * ρ ^ n := by
  obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hz
  have hw : w ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [eval_U_joukowski n hw]
  exact norm_homogeneousSum_le h1 h2 n

/-- **Chebyshev derivative estimate.** `|T_r'| ≤ r² ρ^r` on the filled Bernstein ellipse of
`[-1, 1]` (manuscript `eq:single-panel-interpolation-bounds`). -/
theorem norm_eval_derivative_T_le {ρ : ℝ} {z : ℂ} (hz : z ∈ bernsteinEllipse ρ) (r : ℕ) :
    ‖(derivative (Chebyshev.T ℂ (r : ℤ))).eval z‖ ≤ (r : ℝ) ^ 2 * ρ ^ r := by
  have hρ : 1 ≤ ρ := by
    obtain ⟨w, ⟨h1, h2⟩, _⟩ := hz
    exact h1.trans h2
  cases r with
  | zero => simp
  | succ m =>
    have he : (derivative (Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ))).eval z =
        ((m + 1 : ℕ) : ℂ) * (Chebyshev.U ℂ (m : ℤ)).eval z := by
      rw [Chebyshev.T_derivative_eq_U]
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
      simp
    rw [he, norm_mul]
    have hU := norm_eval_U_le hz m
    have hc : ‖((m + 1 : ℕ) : ℂ)‖ = (m + 1 : ℝ) := by
      rw [Complex.norm_natCast]; push_cast; ring
    rw [hc]
    calc (m + 1 : ℝ) * ‖(Chebyshev.U ℂ (m : ℤ)).eval z‖
        ≤ (m + 1) * ((m + 1) * ρ ^ m) := mul_le_mul_of_nonneg_left hU (by positivity)
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * ρ ^ (m + 1) := by
          push_cast
          have : ρ ^ m ≤ ρ ^ (m + 1) := pow_le_pow_right₀ hρ (by omega)
          nlinarith [sq_nonneg ((m : ℝ) + 1), pow_nonneg (by linarith : (0 : ℝ) ≤ ρ) m]

/-! ### Derivative of a Chebyshev expansion -/

section Derivative

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The coefficientwise derivative of `chebyshevReconstructC` in the complex panel coordinate. -/
def chebyshevReconstructDerivC (a b : ℝ) (c : Fin (N + 1) → V) (z : ℂ) : V :=
  ∑ r : Fin (N + 1), (2 / ((b - a : ℝ) : ℂ) *
    (derivative (Chebyshev.T ℂ ((r : ℕ) : ℤ))).eval (panelCoordinateC a b z)) • c r

theorem hasDerivAt_chebyshevReconstructC (a b : ℝ) (c : Fin (N + 1) → V) (z : ℂ) :
    HasDerivAt (chebyshevReconstructC a b c) (chebyshevReconstructDerivC a b c z) z := by
  unfold chebyshevReconstructC chebyshevReconstructDerivC
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun (r : Fin (N + 1)) _ =>
    (((Chebyshev.T ℂ (((r : ℕ)) : ℤ)).comp (panelCoordinatePolynomialC a b)).hasDerivAt z).smul_const
      (c r)) using 1
  · funext y
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [eval_comp]
  · refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [derivative_comp, eval_mul, eval_comp, panelCoordinatePolynomialC_eval]
    congr 1
    simp [panelCoordinatePolynomialC]

/-- The derivative of a Chebyshev expansion on `E_ρ([a, b])`:
`‖∂_u ∑ T_r c_r‖ ≤ (2/(b-a)) ∑ r² ρ^r ‖c_r‖`. -/
theorem norm_chebyshevReconstructDerivC_le {a b : ℝ} (hab : a < b) (c : Fin (N + 1) → V)
    {ρ : ℝ} {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖chebyshevReconstructDerivC a b c u‖ ≤
      2 / (b - a) * ∑ r : Fin (N + 1), ((r : ℕ) : ℝ) ^ 2 * (ρ ^ (r : ℕ) * ‖c r‖) := by
  unfold chebyshevReconstructDerivC
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_smul, norm_mul, norm_div, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hab)]
  have hT := norm_eval_derivative_T_le (panelCoordinateC_mem_bernsteinEllipse hab hu) (r : ℕ)
  calc 2 / (b - a) * ‖(derivative (Chebyshev.T ℂ (((r : ℕ)) : ℤ))).eval (panelCoordinateC a b u)‖ *
        ‖c r‖
      ≤ 2 / (b - a) * (((r : ℕ) : ℝ) ^ 2 * ρ ^ (r : ℕ)) * ‖c r‖ := by
        gcongr
    _ = _ := by ring

theorem hasDerivAt_lobattoInterpolateC (N : ℕ) (a b : ℝ) (v : Fin (N + 1) → V) (z : ℂ) :
    HasDerivAt (lobattoInterpolateC N a b v)
      (chebyshevReconstructDerivC a b (lobattoChebyshevCoefficient N v) z) z :=
  hasDerivAt_chebyshevReconstructC a b _ z

theorem sum_sq_fin_le (N : ℕ) :
    ∑ r : Fin (N + 1), ((r : ℕ) : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) ^ 3 := by
  calc ∑ r : Fin (N + 1), ((r : ℕ) : ℝ) ^ 2 ≤ ∑ _r : Fin (N + 1), ((N + 1 : ℕ) : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        have : ((r : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast r.isLt.le
        exact pow_le_pow_left₀ (by positivity) this 2
    _ = ((N + 1 : ℕ) : ℝ) ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

variable [CompleteSpace V]

/-- **Derivative of the interpolant of analytic data, fixed ellipse `ρ ≥ 1.04`**
(`eq:single-panel-interpolation-bounds`, second bound, with explicit constant): on `E_ρ([a, b])`,
`‖∂_u Î v‖ ≤ 108 J³ M / (b - a)`, `J = N + 1`, for nodal data `v` of an analytic function bounded
by `M` on the boundary of `E_ρ([a, b])`. -/
theorem norm_lobattoInterpolateDerivC_le_of_analytic_ge {N : ℕ} (hN : 0 < N) {a b ρ M : ℝ}
    {f : ℂ → V} (hab : a < b) (hρ : 1.04 ≤ ρ) (hf : AnalyticOnBernsteinEllipse a b ρ M f)
    {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖chebyshevReconstructDerivC a b (lobattoChebyshevCoefficient N (lobattoNodalData hN a b f)) u‖ ≤
      ((N + 1 : ℕ) : ℝ) ^ 3 * (108 * M) / (b - a) := by
  refine (norm_chebyshevReconstructDerivC_le hab _ hu).trans ?_
  have hM0 : 0 ≤ M := by
    obtain ⟨_, _, _, _, hM⟩ := hf
    have hρ1 : 1 < ρ := by linarith
    have := (norm_nonneg _).trans (norm_chebyshevEllipseCoeff_le hρ1 hM 0)
    simpa using this
  have hba : 0 < b - a := sub_pos.mpr hab
  calc 2 / (b - a) * ∑ r : Fin (N + 1), ((r : ℕ) : ℝ) ^ 2 *
        (ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖)
      ≤ 2 / (b - a) * ∑ r : Fin (N + 1), ((r : ℕ) : ℝ) ^ 2 * (54 * M) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge hN hab hρ hf r)
          (sq_nonneg _)
    _ = 2 / (b - a) * ((∑ r : Fin (N + 1), ((r : ℕ) : ℝ) ^ 2) * (54 * M)) := by
        rw [Finset.sum_mul]
    _ ≤ 2 / (b - a) * (((N + 1 : ℕ) : ℝ) ^ 3 * (54 * M)) := by
        gcongr
        exact sum_sq_fin_le N
    _ = _ := by field_simp; ring

end Derivative

end SqrtDiffusion.Predictor
