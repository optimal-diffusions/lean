import SqrtDiffusion.Predictor.PanelIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# The log-free partial-integration estimate for Chebyshev–Lobatto interpolation

`eq:partial-integration` of the manuscript (`lem:picard-contraction`, proof):
for nodal data `v` on the `J = N + 1` Chebyshev–Lobatto nodes of `[a, b]` and every `u ∈ [a, b]`,

`‖∫_a^u (ℐ_{J,[a,b]} v)(t) dt‖ ≤ C (b - a) ‖v‖_nodes`,

with an absolute constant `C` (here `C = 2`; the manuscript has `π/2` from Chen et al.,
Lemma B.2 and Remark B.3).

## Proof (scalar kernel, discrete Parseval, Cauchy–Schwarz over the modes)

The vector estimate follows from the scalar one,
`∑_j |w_j(u)| ≤ C (b - a)` with `w_j(u) = ∫_a^u ℓ_j` (`ℓ_j` the cardinal Lagrange
polynomials of the Lobatto nodes), since `∫_a^u ℐ v = ∑_j w_j(u) v_j`.

* Choose the signs `ε_j = sign w_j(u)`. Then `∑_j |w_j(u)| = ∑_r Φ_r(u) c_r(ε)`, where `c_r(ε)` are
  the DCT-I coefficients of `ε` (`lobattoChebyshevCoefficient`) and
  `Φ_r(u) = ∫_a^u T_r(x(t)) dt` (`integratedLobatto_eq_integratedChebyshev`).
* Discrete Parseval for DCT-I (`sum_sq_div_lobattoChebyshevCoefficient`):
  `∑_r c_r^2 / m_r = (2/N) ∑_j s_j ε_j^2 ≤ 2`, `m_r`, `s_j` the endpoint half-weights.
* Cauchy–Schwarz: `(∑_r Φ_r c_r)^2 ≤ (∑_r c_r^2/m_r)(∑_r m_r Φ_r(u)^2)`.
* Explicit antiderivatives (`chebyshevAntiderivative`): `Φ_0 = u - a`, `Φ_1 = ((b-a)/4)(x^2-1)`,
  `Φ_r = ((b-a)/4)(T_{r+1}/(r+1) - T_{r-1}/(r-1))` up to the constant, so `|Φ_r| ≤ (b-a) r/(r^2-1)`
  and `m_r Φ_r^2 ≤ (b-a)^2 δ_r`, `δ_0 = 1/2`, `δ_1 = 1/16`, `δ_r = 1/(r(r-1))` (telescoping).
  Hence `∑_r m_r Φ_r^2 ≤ (25/16)(b-a)^2` independently of `N` (no logarithm).

Result: `(∑_j |w_j(u)|)^2 ≤ (25/8)(b-a)^2`, i.e. `∑_j |w_j(u)| ≤ (5/(2√2))(b-a) < 2(b-a)`.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace SqrtDiffusion.Predictor

/-! ### Discrete Parseval for DCT-I -/

section Parseval

variable {N : ℕ}

theorem lobattoModeWeight_pos (N : ℕ) (r : Fin (N + 1)) : 0 < lobattoModeWeight N r := by
  unfold lobattoModeWeight; split_ifs <;> norm_num

/-- The inverse DCT-I at the nodes: `v_j = ∑_r T_r(t_j) c_r(v)`. -/
theorem lobattoChebyshevCoefficient_inverse (hN : 0 < N) (v : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) :
    v j = ∑ r, lobattoChebyshevValue N r j * lobattoChebyshevCoefficient N v r := by
  have h := lobattoInterpolate_eq_chebyshev hN (a := 0) (b := 1) zero_lt_one v
    (lobattoNode (N + 1) (by omega) 0 1 j)
  rw [lobattoInterpolate_at_node _ zero_lt_one] at h
  rw [h]
  unfold chebyshevReconstruct
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [panelCoordinate_lobattoNode hN zero_lt_one, smul_eq_mul]
  rfl

/-- **Discrete Parseval identity for DCT-I** (real data):
`∑_r c_r^2 / m_r = (2/N) ∑_j s_j v_j^2`. -/
theorem sum_sq_div_lobattoChebyshevCoefficient (hN : 0 < N) (v : Fin (N + 1) → ℝ) :
    ∑ r, (lobattoChebyshevCoefficient N v r) ^ 2 / lobattoModeWeight N r =
      2 / N * ∑ j, lobattoSampleWeight N j * (v j) ^ 2 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Fin (N + 1) → ℝ := fun r => ∑ j, lobattoSampleWeight N j *
    lobattoChebyshevValue N r j * v j with hS
  have hc : ∀ r, lobattoChebyshevCoefficient N v r = (2 / N * lobattoModeWeight N r) * S r := by
    intro r
    simp only [lobattoChebyshevCoefficient, smul_eq_mul, hS]
  have h1 : ∑ j, lobattoSampleWeight N j * (v j) ^ 2 =
      ∑ r, lobattoChebyshevCoefficient N v r * S r := by
    calc ∑ j, lobattoSampleWeight N j * (v j) ^ 2
        = ∑ j, lobattoSampleWeight N j * v j *
            ∑ r, lobattoChebyshevValue N r j * lobattoChebyshevCoefficient N v r := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← lobattoChebyshevCoefficient_inverse hN v j]; ring
      _ = ∑ r, lobattoChebyshevCoefficient N v r * S r := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hS]; simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hm := (lobattoModeWeight_pos N r).ne'
  rw [hc r]
  field_simp

/-- For data bounded by `1` in absolute value: `∑_r c_r^2 / m_r ≤ 2`. -/
theorem sum_sq_div_lobattoChebyshevCoefficient_le_two (hN : 0 < N) (v : Fin (N + 1) → ℝ)
    (hv : ∀ j, |v j| ≤ 1) :
    ∑ r, (lobattoChebyshevCoefficient N v r) ^ 2 / lobattoModeWeight N r ≤ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sum_sq_div_lobattoChebyshevCoefficient hN]
  have : ∑ j, lobattoSampleWeight N j * (v j) ^ 2 ≤ N := by
    calc ∑ j, lobattoSampleWeight N j * (v j) ^ 2
        ≤ ∑ j, lobattoSampleWeight N j * 1 := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
            (lobattoSampleWeight_nonneg N j)
          have := hv j
          nlinarith [abs_nonneg (v j), sq_abs (v j)]
      _ = N := by simp only [mul_one]; exact sum_lobattoSampleWeight hN
  calc 2 / (N : ℝ) * ∑ j, lobattoSampleWeight N j * (v j) ^ 2 ≤ 2 / N * N :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 := by field_simp

end Parseval

/-! ### Explicit antiderivatives of the Chebyshev polynomials -/

section Antiderivative

/-- An explicit polynomial antiderivative of `T_r` in the variable `x`:
`x`, `x²/2`, and `½(T_{r+1}/(r+1) - T_{r-1}/(r-1))` for `r ≥ 2`. -/
def chebyshevAntiderivative : ℕ → Polynomial ℝ
  | 0 => X
  | 1 => C (1 / 2) * X ^ 2
  | n + 2 => C (1 / 2) * (C (1 / ((n : ℝ) + 3)) * Chebyshev.T ℝ ((n : ℤ) + 3) -
      C (1 / ((n : ℝ) + 1)) * Chebyshev.T ℝ ((n : ℤ) + 1))

/-- The oscillation bound for `chebyshevAntiderivative r` on `[-1, 1]`:
`2`, `1/2`, and `1/(r+1) + 1/(r-1)`. -/
def chebyshevAntiderivativeBound : ℕ → ℝ
  | 0 => 2
  | 1 => 1 / 2
  | n + 2 => 1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 1)

theorem derivative_chebyshevAntiderivative (r : ℕ) :
    derivative (chebyshevAntiderivative r) = Chebyshev.T ℝ (r : ℤ) := by
  match r with
  | 0 => simp [chebyshevAntiderivative]
  | 1 =>
    apply Polynomial.funext
    intro x
    simp [chebyshevAntiderivative, derivative_mul]
    ring
  | n + 2 =>
    have h3 := Chebyshev.T_derivative_eq_U (R := ℝ) ((n : ℤ) + 3)
    have h1 := Chebyshev.T_derivative_eq_U (R := ℝ) ((n : ℤ) + 1)
    have hU := Chebyshev.two_mul_T_eq_U_sub_U (R := ℝ) (n : ℤ)
    rw [show (n : ℤ) + 3 - 1 = (n : ℤ) + 2 by ring] at h3
    rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring] at h1
    simp only [chebyshevAntiderivative, derivative_mul, derivative_C, derivative_sub, zero_mul,
      zero_add, h3, h1]
    apply Polynomial.funext
    intro x
    have hUx := congrArg (fun p : Polynomial ℝ => p.eval x) hU
    simp only [eval_mul, eval_sub, eval_ofNat] at hUx
    have e : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    rw [e]
    simp only [eval_mul, eval_sub, eval_C, eval_intCast]
    push_cast
    field_simp
    linear_combination (-1 : ℝ) * hUx
theorem abs_sub_chebyshevAntiderivative_le (r : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    |(chebyshevAntiderivative r).eval y - (chebyshevAntiderivative r).eval (-1)| ≤
      chebyshevAntiderivativeBound r := by
  have hT : ∀ m : ℤ, |(Chebyshev.T ℝ m).eval y - (Chebyshev.T ℝ m).eval (-1)| ≤ 2 := by
    intro m
    have h1 := Chebyshev.abs_eval_T_real_le_one m hy
    have h2 := Chebyshev.abs_eval_T_real_le_one m (x := -1) (by norm_num)
    calc _ ≤ |eval y (Chebyshev.T ℝ m)| + |eval (-1) (Chebyshev.T ℝ m)| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hy2 := abs_le.mp hy
  match r with
  | 0 =>
    simp only [chebyshevAntiderivative, chebyshevAntiderivativeBound, eval_X]
    rw [abs_le]; constructor <;> linarith
  | 1 =>
    simp only [chebyshevAntiderivative, chebyshevAntiderivativeBound, eval_mul, eval_C, eval_pow,
      eval_X]
    rw [abs_le]; constructor <;> nlinarith
  | n + 2 =>
    have hA := abs_le.mp (hT ((n : ℤ) + 3))
    have hB := abs_le.mp (hT ((n : ℤ) + 1))
    have hp : 0 < 1 / ((n : ℝ) + 3) := by positivity
    have hq : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simp only [chebyshevAntiderivative, chebyshevAntiderivativeBound, eval_mul, eval_sub, eval_C]
    rw [abs_le]
    have e1 := mul_le_mul_of_nonneg_left hA.1 hp.le
    have e2 := mul_le_mul_of_nonneg_left hA.2 hp.le
    have e3 := mul_le_mul_of_nonneg_left hB.1 hq.le
    have e4 := mul_le_mul_of_nonneg_left hB.2 hq.le
    constructor <;> nlinarith

theorem derivative_panelCoordinatePolynomial (a b : ℝ) :
    derivative (panelCoordinatePolynomial a b) = C (2 / (b - a)) := by
  simp [panelCoordinatePolynomial]

/-- The primitive based at `a` of `P` is `q - q(a)` for any polynomial `q` with `q' = P`. -/
theorem basedPolynomialPrimitive_eq_of_derivative_eq (a : ℝ) {P q : Polynomial ℝ}
    (h : derivative q = P) :
    basedPolynomialPrimitive a P = q - C (q.eval a) := by
  have hd : derivative (basedPolynomialPrimitive a P - (q - C (q.eval a))) = 0 := by
    simp [h]
  have hc := eq_C_of_derivative_eq_zero hd
  have h0 : (basedPolynomialPrimitive a P - (q - C (q.eval a))).eval a = 0 := by simp
  rw [hc, eval_C] at h0
  rw [h0, C_0] at hc
  exact sub_eq_zero.mp hc

theorem panelCoordinate_left (a b : ℝ) : panelCoordinate a b a = -1 := by
  simp [panelCoordinate]

/-- Closed form of the integrated Chebyshev basis function of a panel:
`∫_a^u T_r(x(t)) dt = ((b-a)/2) (p_r(x(u)) - p_r(-1))`, `p_r = chebyshevAntiderivative r`. -/
theorem eval_basedPolynomialPrimitive_chebyshev {a b : ℝ} (hab : a < b) (r : ℕ) (u : ℝ) :
    (basedPolynomialPrimitive a ((Chebyshev.T ℝ (r : ℕ)).comp
      (panelCoordinatePolynomial a b))).eval u =
      (b - a) / 2 * ((chebyshevAntiderivative r).eval (panelCoordinate a b u) -
        (chebyshevAntiderivative r).eval (-1)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hq : derivative (C ((b - a) / 2) * (chebyshevAntiderivative r).comp
      (panelCoordinatePolynomial a b)) =
      (Chebyshev.T ℝ (r : ℕ)).comp (panelCoordinatePolynomial a b) := by
    rw [derivative_C_mul, derivative_comp, derivative_panelCoordinatePolynomial,
      derivative_chebyshevAntiderivative, ← mul_assoc, ← C_mul,
      show (b - a) / 2 * (2 / (b - a)) = 1 by field_simp, C_1, one_mul]
  rw [basedPolynomialPrimitive_eq_of_derivative_eq a hq]
  simp only [eval_sub, eval_mul, eval_C, eval_comp, panelCoordinatePolynomial_eval,
    panelCoordinate_left a b]
  ring

theorem abs_eval_basedPolynomialPrimitive_chebyshev_le {a b u : ℝ} (hab : a < b)
    (hu : u ∈ Set.Icc a b) (r : ℕ) :
    |(basedPolynomialPrimitive a ((Chebyshev.T ℝ (r : ℕ)).comp
      (panelCoordinatePolynomial a b))).eval u| ≤
      (b - a) / 2 * chebyshevAntiderivativeBound r := by
  rw [eval_basedPolynomialPrimitive_chebyshev hab, abs_mul,
    abs_of_pos (by linarith : 0 < (b - a) / 2)]
  exact mul_le_mul_of_nonneg_left
    (abs_sub_chebyshevAntiderivative_le r (abs_panelCoordinate_le_one hab hu))
    (by linarith)

/-- The weights `δ_0 = 1/2`, `δ_1 = 1/16`, `δ_r = 1/(r(r-1))` (`r ≥ 2`) of the telescoping bound. -/
def partialIntegrationWeight : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 16
  | n + 2 => 1 / (((n : ℝ) + 2) * ((n : ℝ) + 1))

theorem sum_range_partialIntegrationWeight (n : ℕ) :
    ∑ r ∈ Finset.range (n + 2), partialIntegrationWeight r = 25 / 16 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [Finset.sum_range_succ, partialIntegrationWeight]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [partialIntegrationWeight]
    push_cast
    field_simp
    ring

theorem sum_partialIntegrationWeight_le (N : ℕ) :
    ∑ r : Fin (N + 1), partialIntegrationWeight r ≤ 25 / 16 := by
  rw [Fin.sum_univ_eq_sum_range partialIntegrationWeight (N + 1)]
  rcases N with _ | n
  · norm_num [partialIntegrationWeight]
  · rw [sum_range_partialIntegrationWeight n]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- `m_r Φ_r(u)² ≤ (b-a)² δ_r`, for a weight `m ≤ 1` (`m ≤ 1/2` when `r = 0`). -/
theorem weight_mul_sq_primitive_le {a b u : ℝ} (hab : a < b) (hu : u ∈ Set.Icc a b) (r : ℕ)
    {m : ℝ} (hm1 : m ≤ 1) (hmr : r = 0 → m ≤ 1 / 2) :
    m * (basedPolynomialPrimitive a ((Chebyshev.T ℝ (r : ℕ)).comp
      (panelCoordinatePolynomial a b))).eval u ^ 2 ≤ (b - a) ^ 2 * partialIntegrationWeight r := by
  have h := abs_eval_basedPolynomialPrimitive_chebyshev_le hab hu r
  have hsq := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hba : 0 < b - a := sub_pos.mpr hab
  set Φ := (basedPolynomialPrimitive a ((Chebyshev.T ℝ (r : ℕ)).comp
      (panelCoordinatePolynomial a b))).eval u
  match r with
  | 0 =>
    have := hmr rfl
    simp only [chebyshevAntiderivativeBound, partialIntegrationWeight] at hsq ⊢
    nlinarith [sq_nonneg Φ, sq_nonneg (b - a)]
  | 1 =>
    simp only [chebyshevAntiderivativeBound, partialIntegrationWeight] at hsq ⊢
    nlinarith [sq_nonneg Φ, sq_nonneg (b - a)]
  | n + 2 =>
    simp only [chebyshevAntiderivativeBound, partialIntegrationWeight] at hsq ⊢
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hkey : ((1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 1)) / 2 * 1) ^ 2 ≤
        1 / (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
      rw [mul_one, div_pow, div_add_div _ _ (by positivity) (by positivity), div_pow,
        div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn hn, mul_nonneg hn (mul_nonneg hn hn)]
    have hΦ : Φ ^ 2 ≤ (b - a) ^ 2 * (1 / (((n : ℝ) + 2) * ((n : ℝ) + 1))) := by
      calc Φ ^ 2 ≤ ((b - a) / 2 * (1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 1))) ^ 2 := hsq
        _ = (b - a) ^ 2 * ((1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 1)) / 2 * 1) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hkey (sq_nonneg _)
    calc m * Φ ^ 2 ≤ 1 * Φ ^ 2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hΦ

end Antiderivative

/-! ### The scalar kernel bound and the vector estimate -/

section Main

variable {N : ℕ}

/-- The scalar weights `w_j(u) = ∫_a^u ℓ_j`, `ℓ_j` the cardinal polynomials of the Lobatto nodes. -/
def integratedLagrangeWeight (hN : 0 < N) (a b : ℝ) (j : Fin (N + 1)) (u : ℝ) : ℝ :=
  (basedPolynomialPrimitive a
    (Lagrange.basis Finset.univ (lobattoNode (N + 1) (by omega) a b) j)).eval u

/-- **Scalar kernel bound, squared form** (`eq:partial-integration`, Lemma B.2 of Chen et al. with
kernel `1{t ≤ u}`): `(∑_j |∫_a^u ℓ_j|)² ≤ (25/8) (b-a)²`, uniformly in `N`. -/
theorem sum_abs_integratedLagrangeWeight_sq_le (hN : 0 < N) {a b u : ℝ} (hab : a < b)
    (hu : u ∈ Set.Icc a b) :
    (∑ j, |integratedLagrangeWeight hN a b j u|) ^ 2 ≤ 25 / 8 * (b - a) ^ 2 := by
  set w : Fin (N + 1) → ℝ := fun j => integratedLagrangeWeight hN a b j u with hw
  set ε : Fin (N + 1) → ℝ := fun j => if 0 ≤ w j then 1 else -1 with hε
  have hε1 : ∀ j, |ε j| ≤ 1 := by
    intro j; simp only [hε]; split_ifs <;> simp
  have h1 : ∑ j, |w j| = integratedLobatto (by omega : 2 ≤ N + 1) a b ε u := by
    unfold integratedLobatto
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul]
    change |w j| = w j * ε j
    simp only [hε]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (not_le.mp h)]; ring
  set c := lobattoChebyshevCoefficient N ε with hc
  set Φ : Fin (N + 1) → ℝ := fun r => (basedPolynomialPrimitive a ((Chebyshev.T ℝ (r : ℕ)).comp
      (panelCoordinatePolynomial a b))).eval u with hΦ
  have h2 : ∑ j, |w j| = ∑ r, Φ r * c r := by
    rw [h1, integratedLobatto_eq_integratedChebyshev hN hab]
    unfold integratedChebyshev
    exact Finset.sum_congr rfl fun r _ => by rw [smul_eq_mul]
  set m : Fin (N + 1) → ℝ := fun r => lobattoModeWeight N r with hm
  have hmpos : ∀ r, 0 < m r := fun r => lobattoModeWeight_pos N r
  have hcs : (∑ r, Φ r * c r) ^ 2 ≤ (∑ r, c r ^ 2 / m r) * (∑ r, m r * Φ r ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => c r / Real.sqrt (m r))
      (fun r => Real.sqrt (m r) * Φ r)
    have e1 : ∀ r, c r / Real.sqrt (m r) * (Real.sqrt (m r) * Φ r) = Φ r * c r := by
      intro r
      have := Real.sqrt_pos.mpr (hmpos r)
      field_simp
    have e2 : ∀ r, (c r / Real.sqrt (m r)) ^ 2 = c r ^ 2 / m r := by
      intro r; rw [div_pow, Real.sq_sqrt (hmpos r).le]
    have e3 : ∀ r, (Real.sqrt (m r) * Φ r) ^ 2 = m r * Φ r ^ 2 := by
      intro r; rw [mul_pow, Real.sq_sqrt (hmpos r).le]
    simpa only [e1, e2, e3] using this
  have hpar : ∑ r, c r ^ 2 / m r ≤ 2 :=
    sum_sq_div_lobattoChebyshevCoefficient_le_two hN ε hε1
  have hsum : ∑ r, m r * Φ r ^ 2 ≤ 25 / 16 * (b - a) ^ 2 := by
    calc ∑ r, m r * Φ r ^ 2 ≤ ∑ r : Fin (N + 1), (b - a) ^ 2 * partialIntegrationWeight r := by
          refine Finset.sum_le_sum fun r _ => ?_
          refine weight_mul_sq_primitive_le hab hu r (m := m r) ?_ ?_
          · exact lobattoModeWeight_le_one N r
          · intro h0
            have : r = 0 := Fin.ext h0
            simp [hm, lobattoModeWeight, this]
      _ = (b - a) ^ 2 * ∑ r : Fin (N + 1), partialIntegrationWeight r := by rw [Finset.mul_sum]
      _ ≤ (b - a) ^ 2 * (25 / 16) :=
          mul_le_mul_of_nonneg_left (sum_partialIntegrationWeight_le N) (sq_nonneg _)
      _ = 25 / 16 * (b - a) ^ 2 := by ring
  have hsum0 : 0 ≤ ∑ r, m r * Φ r ^ 2 :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hmpos r).le (sq_nonneg _)
  calc (∑ j, |integratedLagrangeWeight hN a b j u|) ^ 2 = (∑ r, Φ r * c r) ^ 2 := by rw [← h2]
    _ ≤ (∑ r, c r ^ 2 / m r) * (∑ r, m r * Φ r ^ 2) := hcs
    _ ≤ 2 * (25 / 16 * (b - a) ^ 2) :=
        mul_le_mul hpar hsum hsum0 (by norm_num)
    _ = 25 / 8 * (b - a) ^ 2 := by ring

/-- **Scalar kernel bound**: `∑_j |∫_a^u ℓ_j| ≤ 2 (b - a)` for `u ∈ [a, b]`, uniformly in `N`. -/
theorem sum_abs_integratedLagrangeWeight_le (hN : 0 < N) {a b u : ℝ} (hab : a < b)
    (hu : u ∈ Set.Icc a b) :
    ∑ j, |integratedLagrangeWeight hN a b j u| ≤ 2 * (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  have := sum_abs_integratedLagrangeWeight_sq_le hN hab hu
  nlinarith [sq_nonneg (b - a)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Log-free partial integration** (`eq:partial-integration`): for every `u ∈ [a, b]`,
`‖∫_a^u ℐ_{N+1,[a,b]} v‖ ≤ 2 (b - a) ‖v‖_nodes`, in the form of the finite-sum primitive. -/
theorem norm_integratedLobatto_le_two_mul (hN : 0 < N) {a b u : ℝ} (hab : a < b)
    (hu : u ∈ Set.Icc a b) (v : Fin (N + 1) → E) :
    ‖integratedLobatto (by omega : 2 ≤ N + 1) a b v u‖ ≤ 2 * (b - a) * ‖v‖ := by
  unfold integratedLobatto
  calc ‖∑ j, (basedPolynomialPrimitive a
        (Lagrange.basis Finset.univ (lobattoNode (N + 1) (by omega) a b) j)).eval u • v j‖
      ≤ ∑ j, |integratedLagrangeWeight hN a b j u| * ‖v‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |integratedLagrangeWeight hN a b j u|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ 2 * (b - a) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (sum_abs_integratedLagrangeWeight_le hN hab hu) (norm_nonneg _)

/-- The same bound for the exact interval integral of the interpolant. -/
theorem norm_intervalIntegral_lobattoInterpolate_le_two_mul [CompleteSpace E] (hN : 0 < N)
    {a b u : ℝ} (hab : a < b) (hu : u ∈ Set.Icc a b) (v : Fin (N + 1) → E) :
    ‖∫ t in a..u, lobattoInterpolate (by omega : 2 ≤ N + 1) a b v t‖ ≤ 2 * (b - a) * ‖v‖ := by
  rw [← integratedLobatto_eq_integral]
  exact norm_integratedLobatto_le_two_mul hN hab hu v

/-- Bound by a maximum of nodal norms. -/
theorem norm_integratedLobatto_le_two_mul_of_le (hN : 0 < N) {a b u B : ℝ} (hab : a < b)
    (hu : u ∈ Set.Icc a b) (v : Fin (N + 1) → E) (hv : ‖v‖ ≤ B) :
    ‖integratedLobatto (by omega : 2 ≤ N + 1) a b v u‖ ≤ 2 * (b - a) * B :=
  (norm_integratedLobatto_le_two_mul hN hab hu v).trans
    (mul_le_mul_of_nonneg_left hv (by linarith [sub_pos.mpr hab]))

end Main

end SqrtDiffusion.Predictor
