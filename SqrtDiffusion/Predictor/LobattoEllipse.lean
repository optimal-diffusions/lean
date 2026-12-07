import SqrtDiffusion.Predictor.EllipseGrowth
import SqrtDiffusion.Predictor.LebesgueConstant

/-!
# The actual Lobatto interpolant on Bernstein ellipses

This module extends the actual Chebyshev–Lobatto interpolant of
`SqrtDiffusion.Predictor.lobattoInterpolate` to complex arguments through its Chebyshev
expansion (the interpolant is a polynomial, so the extension is the unique polynomial one)
and records the deterministic growth bounds on `E_ρ([a, b])`.

Data take values in a **complex** normed space `E` (a real vector in `ℝ^d` is handled through
the complexification `ℂ^d` with the same Euclidean norm). The real space structure is the
restriction of scalars of `E`; for real arguments the extension agrees with `lobattoInterpolate`.

Two versions of the growth bound are proved.

* `norm_lobattoInterpolateC_le_two_degree_mul_pow` (coefficient version): from the coefficient
  bound `‖c_r‖ ≤ 2 ‖v‖` of `norm_lobattoChebyshevCoefficient_le_two`,
  `sup_{E_ρ} ‖Î v‖ ≤ 2 N ρ^N ‖v‖`.
* `norm_lobattoInterpolateC_le_pow_mul` (Bernstein version): for any `M` bounding the real
  interpolant on `[a, b]`, `sup_{E_ρ} ‖Î v‖ ≤ ρ^N M`. With the interim real bound `2 N ‖v‖`
  this gives the same `2 N ρ^N ‖v‖`; with a logarithmic Lebesgue constant it would give
  the manuscript's `log(J+1)` form.

For `ρ_J = 1 + c_ρ/J` one has `ρ_J^{J-1} ≤ e^{c_ρ}`.
-/

noncomputable section

open Polynomial

namespace SqrtDiffusion.Predictor

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The complex evaluation of a finite Chebyshev expansion in the panel coordinate,
`z ↦ ∑_r T_r(panelCoordinateC a b z) c_r`. -/
def chebyshevReconstructC (a b : ℝ) (c : Fin (N + 1) → E) (z : ℂ) : E :=
  ∑ r : Fin (N + 1), (Chebyshev.T ℂ ((r : ℕ) : ℤ)).eval (panelCoordinateC a b z) • c r

/-- The analytic (polynomial) extension to `ℂ` of the actual Lobatto interpolant of the
nodal data `v`: the Chebyshev expansion with the computed DCT-I coefficients. -/
def lobattoInterpolateC (N : ℕ) (a b : ℝ) (v : Fin (N + 1) → E) (z : ℂ) : E :=
  chebyshevReconstructC a b (lobattoChebyshevCoefficient N v) z

/-- A scalar polynomial representing the complex panel coordinate. -/
def panelCoordinatePolynomialC (a b : ℝ) : Polynomial ℂ :=
  C (2 / ((b - a : ℝ) : ℂ)) * X + C (-(2 * (a : ℂ)) / ((b - a : ℝ) : ℂ) - 1)

@[simp]
theorem panelCoordinatePolynomialC_eval (a b : ℝ) (z : ℂ) :
    (panelCoordinatePolynomialC a b).eval z = panelCoordinateC a b z := by
  simp only [panelCoordinatePolynomialC, panelCoordinateC, eval_add, eval_mul, eval_C, eval_X]
  ring

/-- For real arguments, the complex expansion is the real one. -/
theorem chebyshevReconstructC_ofReal (a b : ℝ) (c : Fin (N + 1) → E) (u : ℝ) :
    chebyshevReconstructC a b c (u : ℂ) = chebyshevReconstruct a b c u := by
  unfold chebyshevReconstructC chebyshevReconstruct
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [panelCoordinateC_ofReal, ← Chebyshev.complex_ofReal_eval_T, Complex.coe_smul]

/-- On the real panel the extension is the actual Lobatto interpolant. -/
theorem lobattoInterpolateC_ofReal (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (v : Fin (N + 1) → E) (u : ℝ) :
    lobattoInterpolateC N a b v (u : ℂ) =
      lobattoInterpolate (by omega : 2 ≤ N + 1) a b v u := by
  rw [lobattoInterpolate_eq_chebyshev hN hab, lobattoInterpolateC,
    chebyshevReconstructC_ofReal]

/-- Every `ℂ`-linear functional of a finite Chebyshev expansion is a complex polynomial of
degree at most `N`. -/
theorem exists_polynomial_chebyshevReconstructC (a b : ℝ) (c : Fin (N + 1) → E)
    (φ : StrongDual ℂ E) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ N ∧
      ∀ z, φ (chebyshevReconstructC a b c z) = q.eval z := by
  refine ⟨∑ r : Fin (N + 1), C (φ (c r)) *
      (Chebyshev.T ℂ ((r : ℕ) : ℤ)).comp (panelCoordinatePolynomialC a b), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_comp_le.trans ?_
    have h1 : (panelCoordinatePolynomialC a b).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C _).le.trans zero_le_one))
      exact natDegree_mul_le.trans (by simp)
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left _ h1).trans (by simpa using Nat.lt_succ_iff.mp r.isLt)
  · intro z
    simp only [chebyshevReconstructC, map_sum, map_smul, smul_eq_mul, eval_finsetSum, eval_mul,
      eval_C, eval_comp, panelCoordinatePolynomialC_eval]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- **Bernstein version.** If a finite Chebyshev expansion is bounded by `M` on the real
interval `[a, b]`, it is bounded by `ρ^N M` on `E_ρ([a, b])`. -/
theorem norm_chebyshevReconstructC_le_pow_mul {a b : ℝ} (hab : a < b) (c : Fin (N + 1) → E)
    {M : ℝ} (hM : ∀ x : ℝ, x ∈ Set.Icc a b → ‖chebyshevReconstructC a b c (x : ℂ)‖ ≤ M)
    {ρ : ℝ} {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖chebyshevReconstructC a b c u‖ ≤ ρ ^ N * M :=
  bernstein_inequality_panel_vector hab _ (exists_polynomial_chebyshevReconstructC a b c) hM hu

/-- **Coefficient version.** A finite Chebyshev expansion on `E_ρ([a, b])` is bounded by
`∑_r ρ^r ‖c_r‖`. -/
theorem norm_chebyshevReconstructC_le_sum {a b : ℝ} (hab : a < b) (c : Fin (N + 1) → E)
    {ρ : ℝ} {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖chebyshevReconstructC a b c u‖ ≤ ∑ r : Fin (N + 1), ρ ^ (r : ℕ) * ‖c r‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_eval_T_panelCoordinateC_le hab hu r) (norm_nonneg _)

theorem sum_lobattoModeWeight (hN : 0 < N) :
    ∑ r : Fin (N + 1), lobattoModeWeight N r = N := sum_lobattoSampleWeight hN

/-- **Coefficient version for the actual interpolant.** For `ρ ≥ 1`,
`sup_{E_ρ([a,b])} ‖Î v‖ ≤ 2 N ρ^N ‖v‖`, where `‖v‖` is the maximum nodal norm. -/
theorem norm_lobattoInterpolateC_le_two_degree_mul_pow (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {ρ : ℝ} (hρ : 1 ≤ ρ) {u : ℂ} (hu : u ∈ panelEllipse a b ρ) (v : Fin (N + 1) → E) :
    ‖lobattoInterpolateC N a b v u‖ ≤ 2 * N * ρ ^ N * ‖v‖ := by
  refine (norm_chebyshevReconstructC_le_sum hab _ hu).trans ?_
  calc ∑ r : Fin (N + 1), ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N v r‖
      ≤ ∑ r : Fin (N + 1), ρ ^ N * (2 * lobattoModeWeight N r * ‖v‖) := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact mul_le_mul (pow_le_pow_right₀ hρ (Nat.lt_succ_iff.mp r.isLt))
          (norm_lobattoChebyshevCoefficient_le hN v r) (norm_nonneg _) (by positivity)
    _ = 2 * N * ρ ^ N * ‖v‖ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_lobattoModeWeight hN]
        ring

/-- **Bernstein version for the actual interpolant.** If `M` bounds the real interpolant on
`[a, b]`, then `sup_{E_ρ([a,b])} ‖Î v‖ ≤ ρ^N M`. -/
theorem norm_lobattoInterpolateC_le_pow_mul (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (v : Fin (N + 1) → E) {M : ℝ}
    (hM : ∀ x : ℝ, x ∈ Set.Icc a b →
      ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v x‖ ≤ M)
    {ρ : ℝ} {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖lobattoInterpolateC N a b v u‖ ≤ ρ ^ N * M :=
  norm_chebyshevReconstructC_le_pow_mul hab _
    (fun x hx => by rw [← lobattoInterpolateC, lobattoInterpolateC_ofReal hN hab]; exact hM x hx)
    hu

/-- Bernstein's inequality combined with the interim real bound `2 N ‖v‖` of
`norm_lobattoInterpolate_le_two_degree`. -/
theorem norm_lobattoInterpolateC_le_pow_mul_two_degree (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (v : Fin (N + 1) → E) {ρ : ℝ} {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖lobattoInterpolateC N a b v u‖ ≤ ρ ^ N * (2 * N * ‖v‖) :=
  norm_lobattoInterpolateC_le_pow_mul hN hab v
    (fun _ hx => norm_lobattoInterpolate_le_two_degree hN hab hx v) hu

/-! ### The narrow ellipse `ρ_J = 1 + c_ρ / J` -/

/-- The narrow Bernstein parameter `ρ_J = 1 + c_ρ / J`. -/
def rhoJ (cρ : ℝ) (J : ℕ) : ℝ := 1 + cρ / J

theorem one_le_rhoJ {cρ : ℝ} (hc : 0 ≤ cρ) (J : ℕ) : 1 ≤ rhoJ cρ J := by
  unfold rhoJ
  have : 0 ≤ cρ / (J : ℝ) := div_nonneg hc (Nat.cast_nonneg J)
  linarith

/-- `ρ_J^J ≤ e^{c_ρ}`. -/
theorem rhoJ_pow_le_exp {cρ : ℝ} (hc : 0 ≤ cρ) {J : ℕ} (hJ : 0 < J) :
    rhoJ cρ J ^ J ≤ Real.exp cρ := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1 : rhoJ cρ J ≤ Real.exp (cρ / J) := by
    unfold rhoJ; linarith [Real.add_one_le_exp (cρ / (J : ℝ))]
  calc rhoJ cρ J ^ J ≤ Real.exp (cρ / J) ^ J :=
        pow_le_pow_left₀ (by linarith [one_le_rhoJ hc J]) h1 J
    _ = Real.exp cρ := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp

/-- `ρ_J^{J-1} ≤ e^{c_ρ}` (manuscript, proof of `lem:picard-contraction`), and the same
for every power `ρ_J^r` with `r ≤ J`. -/
theorem rhoJ_pow_le_exp_of_le {cρ : ℝ} (hc : 0 ≤ cρ) {J r : ℕ} (hJ : 0 < J) (hr : r ≤ J) :
    rhoJ cρ J ^ r ≤ Real.exp cρ :=
  (pow_le_pow_right₀ (one_le_rhoJ hc J) hr).trans (rhoJ_pow_le_exp hc hJ)

/-- **Narrow coefficient bound** (`eq:narrow-interpolation-bounds`, second part), with the
constant actually proved: for arbitrary nodal data, `ρ_J^r ‖c_r‖ ≤ 2 e^{c_ρ} ‖v‖` for every
Chebyshev coefficient, with no factor depending on `J`. -/
theorem rhoJ_pow_mul_norm_lobattoChebyshevCoefficient_le (hN : 0 < N) {cρ : ℝ} (hc : 0 ≤ cρ)
    (v : Fin (N + 1) → E) (r : Fin (N + 1)) :
    rhoJ cρ (N + 1) ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N v r‖ ≤
      2 * Real.exp cρ * ‖v‖ := by
  have h1 := rhoJ_pow_le_exp_of_le hc (Nat.succ_pos N) (Nat.lt_succ_iff.mp r.isLt |>.trans
    (Nat.le_succ N))
  have h2 := norm_lobattoChebyshevCoefficient_le_two hN v r
  calc _ ≤ Real.exp cρ * (2 * ‖v‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- **Narrow interpolant bound** (`eq:narrow-interpolation-bounds`, first part), with the
constant actually proved: `sup_{E_{ρ_J}} ‖Î v‖ ≤ 2 (J-1) e^{c_ρ} ‖v‖`. This is linear in `J`,
not the manuscript's `log(J+1)`. -/
theorem norm_lobattoInterpolateC_rhoJ_le (hN : 0 < N) {a b : ℝ} (hab : a < b) {cρ : ℝ}
    (hc : 0 ≤ cρ) {u : ℂ} (hu : u ∈ panelEllipse a b (rhoJ cρ (N + 1)))
    (v : Fin (N + 1) → E) :
    ‖lobattoInterpolateC N a b v u‖ ≤ 2 * N * Real.exp cρ * ‖v‖ := by
  have h := norm_lobattoInterpolateC_le_two_degree_mul_pow hN hab (one_le_rhoJ hc (N + 1)) hu v
  have h2 := rhoJ_pow_le_exp_of_le hc (Nat.succ_pos N) (Nat.le_succ N)
  calc _ ≤ 2 * N * rhoJ cρ (N + 1) ^ N * ‖v‖ := h
    _ ≤ 2 * N * Real.exp cρ * ‖v‖ := by
        gcongr

/-! ### Logarithmic versions (Bernstein inequality with the logarithmic Lebesgue constant) -/

/-- Bernstein's inequality with the logarithmic Lebesgue constant of
`lagrangeFactor_lobatto_le_log`: for `ρ ≥ 0` and `z ∈ E_ρ([a, b])`,
`‖Î v z‖ ≤ ρ^N (6 + 2 log N) ‖v‖`. -/
theorem norm_lobattoInterpolateC_le_pow_mul_log (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (v : Fin (N + 1) → E) {ρ : ℝ} {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖lobattoInterpolateC N a b v u‖ ≤ ρ ^ N * ((6 + 2 * Real.log N) * ‖v‖) :=
  norm_lobattoInterpolateC_le_pow_mul hN hab v
    (fun _ hx => norm_lobattoInterpolate_le_log hN hab hx v) hu

/-- **Narrow interpolant bound with the logarithmic constant**
(`eq:narrow-interpolation-bounds`, first part): for `ρ_J = 1 + c_ρ/J`, `J = N + 1`,
`sup_{E_{ρ_J}([a,b])} ‖Î v‖ ≤ e^{c_ρ} (6 + 2 log N) ‖v‖`. -/
theorem norm_lobattoInterpolateC_rhoJ_le_log (hN : 0 < N) {a b : ℝ} (hab : a < b) {cρ : ℝ}
    (hc : 0 ≤ cρ) {u : ℂ} (hu : u ∈ panelEllipse a b (rhoJ cρ (N + 1)))
    (v : Fin (N + 1) → E) :
    ‖lobattoInterpolateC N a b v u‖ ≤ Real.exp cρ * ((6 + 2 * Real.log N) * ‖v‖) := by
  refine (norm_lobattoInterpolateC_le_pow_mul_log hN hab v hu).trans ?_
  refine mul_le_mul_of_nonneg_right (rhoJ_pow_le_exp_of_le hc (Nat.succ_pos N) (Nat.le_succ N)) ?_
  have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  positivity

end SqrtDiffusion.Predictor
