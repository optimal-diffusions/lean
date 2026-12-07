import Mathlib.Analysis.Complex.ExponentialBounds
import SqrtDiffusion.Parameters.RetainedCalibrationLogs
import SqrtDiffusion.Parameters.ReservationLogBounds
import SqrtDiffusion.Parameters.ScheduleScaleBounds

/-! # Scalar estimates for the arithmetic of the v3 main theorems

`docs/implementation/V3-arith.md`.  Elementary facts about `Common` (the constants `C_{𝔏₁}`, `C_{𝔏₂}`, ... and the problem data)
used to discharge the arithmetic hypotheses of `count_of_virtual_failures`, `main_final` and `thm_kl_of_parameters`:

* `arith_two_le_L0`: `𝔏₀ ≥ log 8 ≥ 2` (so constants are absorbed into powers of `𝔏₀`);
* `arith_CL1_le_L1`: `C_{𝔏₁} ≤ 𝔏₁`;
* `arith_log_budget`, `arith_mul_exp_le`: the sharper form of "`C_{𝔏₁}` large": `A + B log 𝔏₁ + E 𝔏₀ ≤ θ 𝔏₁` as soon as
  `max (4E/θ) (3A/θ) (6B/θ)² ≤ C_{𝔏₁}` (`𝔏₀ = 𝔏₁/C_{𝔏₁}`, then `retainedCal_log_budget`), and its multiplicative form;
* `arith_L2_pow_le`: `𝔏₂^m ≤ 𝔏₀^{(⌈C_{𝔏₁}⌉+1) C_{𝔏₂} m}` (the conversion `𝔏₂^C ≤ 𝔏₀^𝖼`);
* `arith_d2_le`, `arith_W_lt`, `arith_inv_xi_sq_le`: `𝔡₂ ≤ e e^{𝔏₀} 𝔏₁^{C_{𝔏₂}+1}`, `W < 2𝔡₂𝔏₁^{C_W}`, `1/ξ² ≤ e^{2𝔏₀}`.
-/

noncomputable section
namespace SqrtDiffusion.Parameters

namespace Common

variable (p : Common)

/-- `𝔏₀ ≥ 2`: the argument of the logarithm exceeds `8` and `log 8 = 3 log 2 > 2`. -/
theorem arith_two_le_L0 : 2 ≤ p.L0 := by
  have h8 := p.eight_lt_logArgument
  have hl8 : 2 ≤ Real.log 8 := by
    have e : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  exact hl8.trans (Real.log_le_log (by norm_num) h8.le)

theorem arith_CL1_le_L1 : p.constants.CL1 ≤ p.L1 := by
  have h := p.arith_two_le_L0
  have h1 := p.constants.one_le_CL1
  show _ ≤ p.constants.CL1 * p.L0
  nlinarith

/-- **The logarithmic budget with the sharp constant**: `A + B log 𝔏₁ + E 𝔏₀ ≤ θ 𝔏₁` as soon as
`max (4E/θ) (3A/θ) (6B/θ)² ≤ C_{𝔏₁}`.  (The `E 𝔏₀` term is `E 𝔏₁/C_{𝔏₁}`; the rest is `retainedCal_log_budget` at `x = 𝔏₁`.) -/
theorem arith_log_budget {θ A B E : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (hB : 0 ≤ B) (_hE : 0 ≤ E)
    (h : max (4 * E / θ) (max (3 * A / θ) ((6 * B / θ) ^ 2)) ≤ p.constants.CL1) :
    A + B * Real.log p.L1 + E * p.L0 ≤ θ * p.L1 := by
  have hC1 : 1 ≤ p.constants.CL1 := p.constants.one_le_CL1
  have hC0 : 0 < p.constants.CL1 := by linarith
  have hL1c := p.arith_CL1_le_L1
  have hL1 : 1 ≤ p.L1 := p.one_lt_L1.le
  have h1 : E * p.L0 ≤ θ * p.L1 / 4 := by
    have h4 : 4 * E / θ ≤ p.constants.CL1 := (le_max_left _ _).trans h
    rw [div_le_iff₀ hθ] at h4
    rw [retainedCal_L0_eq, mul_div_assoc', div_le_iff₀ hC0]
    have : 0 ≤ p.L1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 this]
  have h3 : 3 * A / θ ≤ p.constants.CL1 := (le_max_left _ _).trans ((le_max_right _ _).trans h)
  have h6 : (6 * B / θ) ^ 2 ≤ p.constants.CL1 := (le_max_right _ _).trans ((le_max_right _ _).trans h)
  have hθ' : 0 < 3 * θ / 4 := by positivity
  have ha : 2 * A / (3 * θ / 4) ≤ p.L1 := by
    have : 2 * A / (3 * θ / 4) ≤ 3 * A / θ := by
      rw [div_le_div_iff₀ hθ' hθ]; nlinarith
    linarith
  have hb : (4 * B / (3 * θ / 4)) ^ 2 ≤ p.L1 := by
    have h5 : 4 * B / (3 * θ / 4) ≤ 6 * B / θ := by
      rw [div_le_div_iff₀ hθ' hθ]; nlinarith
    have h0 : 0 ≤ 4 * B / (3 * θ / 4) := by positivity
    have := pow_le_pow_left₀ h0 h5 2
    linarith
  have := retainedCal_log_budget (A := A) (B := B) (θ := 3 * θ / 4) (x := p.L1) hB hθ' hL1 ha hb
  linarith

/-- The multiplicative form: `K 𝔏₁^m e^{e 𝔏₀} e^{-θ𝔏₁} ≤ 1`. -/
theorem arith_mul_exp_le {θ K : ℝ} {m e : ℕ} (hθ : 0 < θ) (hK : 1 ≤ K)
    (h : max (4 * (e : ℝ) / θ) (max (3 * Real.log K / θ) ((6 * (m : ℝ) / θ) ^ 2)) ≤ p.constants.CL1) :
    K * p.L1 ^ m * Real.exp (e * p.L0) * Real.exp (-(θ * p.L1)) ≤ 1 := by
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have key := p.arith_log_budget hθ hlogK (Nat.cast_nonneg m) (Nat.cast_nonneg e) h
  have hK0 : 0 < K := by linarith
  have hL1 := p.L1_pos
  have : K * p.L1 ^ m * Real.exp (e * p.L0) * Real.exp (-(θ * p.L1)) =
      Real.exp (Real.log K + m * Real.log p.L1 + e * p.L0 - θ * p.L1) := by
    have a : Real.exp (m * Real.log p.L1) = p.L1 ^ m := by rw [Real.exp_nat_mul, Real.exp_log hL1]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hK0, a]
  rw [this, Real.exp_le_one_iff]
  linarith

/-- `𝔡₂ ≤ e · e^{𝔏₀} · 𝔏₁^{C_{𝔏₂}+1}`. -/
theorem arith_d2_le : p.d2 ≤ Real.exp 1 * Real.exp p.L0 * p.L1 ^ (p.constants.CL2 + 1) := by
  have h := p.retainedCal_log_d2_le
  have hd := p.d2_pos
  have hL1 := p.L1_pos
  have h2 : p.d2 = Real.exp (Real.log p.d2) := (Real.exp_log hd).symm
  rw [h2]
  calc Real.exp (Real.log p.d2) ≤ Real.exp (p.L0 + 1 + ((p.constants.CL2 : ℝ) + 1) * Real.log p.L1) :=
        Real.exp_le_exp.2 h
    _ = Real.exp 1 * Real.exp p.L0 * p.L1 ^ (p.constants.CL2 + 1) := by
        have e1 : ((p.constants.CL2 : ℝ) + 1) = ((p.constants.CL2 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [e1, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hL1]
        ring

/-- `W < 2 𝔡₂ 𝔏₁^{C_W}`. -/
theorem arith_W_lt : (p.W : ℝ) < 2 * (p.d2 * p.L1 ^ p.constants.CW) := p.reservation_W_lt_twice

/-- `1/ξ² ≤ e^{2𝔏₀}` (`-log ξ ≤ 𝔏₀`). -/
theorem arith_inv_xi_sq_le : 1 / p.problem.xi ^ 2 ≤ Real.exp (2 * p.L0) := by
  have h := p.reservation_log_inputs.2.1
  have hx := p.problem.xi_pos
  have : 1 / p.problem.xi ≤ Real.exp p.L0 := by
    have e : 1 / p.problem.xi = Real.exp (-Real.log p.problem.xi) := by
      rw [Real.exp_neg, Real.exp_log hx, one_div]
    rw [e]; exact Real.exp_le_exp.2 h
  have h0 : 0 ≤ 1 / p.problem.xi := by positivity
  calc 1 / p.problem.xi ^ 2 = (1 / p.problem.xi) ^ 2 := by rw [one_div_pow]
    _ ≤ (Real.exp p.L0) ^ 2 := pow_le_pow_left₀ h0 this 2
    _ = Real.exp (2 * p.L0) := by rw [← Real.exp_nat_mul]; norm_num

/-- `𝔏₂^m ≤ 𝔏₀^{(⌈C_{𝔏₁}⌉ + 1) C_{𝔏₂} m}`: a power of `𝔏₂` is a power of `𝔏₀` (`𝔏₀ ≥ 2`, `C_{𝔏₁} ≤ 2^{⌈C_{𝔏₁}⌉}`). -/
theorem arith_L2_pow_le (m : ℕ) :
    p.L2 ^ m ≤ p.L0 ^ ((⌈p.constants.CL1⌉₊ + 1) * p.constants.CL2 * m) := by
  have hL0 := p.arith_two_le_L0
  have hC1 : 1 ≤ p.constants.CL1 := p.constants.one_le_CL1
  set k := ⌈p.constants.CL1⌉₊ with hk
  have h1 : p.constants.CL1 ≤ p.L0 ^ k := by
    have a : p.constants.CL1 ≤ (k : ℝ) := Nat.le_ceil _
    have b : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have c : (2 : ℝ) ^ k ≤ p.L0 ^ k := pow_le_pow_left₀ (by norm_num) hL0 k
    linarith
  have e : p.L2 ^ m = p.constants.CL1 ^ (p.constants.CL2 * m) * p.L0 ^ (p.constants.CL2 * m) := by
    change ((p.constants.CL1 * p.L0) ^ p.constants.CL2) ^ m = _
    rw [← pow_mul, mul_pow]
  rw [e]
  have h2 : p.constants.CL1 ^ (p.constants.CL2 * m) ≤ p.L0 ^ (k * (p.constants.CL2 * m)) := by
    rw [pow_mul p.L0 k]
    exact pow_le_pow_left₀ (by linarith) h1 _
  have h3 : 0 ≤ p.L0 ^ (p.constants.CL2 * m) := by positivity
  calc p.constants.CL1 ^ (p.constants.CL2 * m) * p.L0 ^ (p.constants.CL2 * m)
      ≤ p.L0 ^ (k * (p.constants.CL2 * m)) * p.L0 ^ (p.constants.CL2 * m) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ = p.L0 ^ ((k + 1) * p.constants.CL2 * m) := by
        rw [← pow_add]; congr 1; ring

/-- `𝔡₂² ≤ e² e^{2𝔏₀} 𝔏₁^{2C_{𝔏₂}+2}`. -/
theorem arith_d2_sq_le :
    p.d2 ^ 2 ≤ Real.exp 2 * Real.exp (2 * p.L0) * p.L1 ^ (2 * p.constants.CL2 + 2) := by
  have hd := p.arith_d2_le
  have hd0 := p.d2_pos
  have e1 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e2 : Real.exp p.L0 ^ 2 = Real.exp (2 * p.L0) := by rw [← Real.exp_nat_mul]; norm_num
  have := pow_le_pow_left₀ hd0.le hd 2
  refine this.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, e1, e2, ← pow_mul]
  ring_nf

/-- `W/ξ² ≤ 2e e^{3𝔏₀} 𝔏₁^{C_{𝔏₂}+1+C_W}`. -/
theorem arith_W_div_xi_le :
    (p.W : ℝ) / p.problem.xi ^ 2 ≤
      2 * Real.exp 1 * Real.exp (3 * p.L0) * p.L1 ^ (p.constants.CL2 + 1 + p.constants.CW) := by
  have hW := p.arith_W_lt
  have hd := p.arith_d2_le
  have hx := p.arith_inv_xi_sq_le
  have hL1 := p.L1_pos
  have hx0 : 0 < p.problem.xi ^ 2 := by have := p.problem.xi_pos; positivity
  rw [div_eq_mul_one_div]
  have h1 : (p.W : ℝ) ≤ 2 * (Real.exp 1 * Real.exp p.L0 * p.L1 ^ (p.constants.CL2 + 1) * p.L1 ^ p.constants.CW) :=
    hW.le.trans (by
      have := mul_le_mul_of_nonneg_right hd (pow_nonneg hL1.le p.constants.CW)
      linarith)
  have h2 := mul_le_mul h1 hx (by positivity) (by positivity)
  refine h2.trans (le_of_eq ?_)
  have e3 : Real.exp (3 * p.L0) = Real.exp p.L0 * Real.exp (2 * p.L0) := by
    rw [← Real.exp_add]; ring_nf
  rw [e3, pow_add, pow_add]
  ring

/-- `W 𝔡₂/ξ² ≤ 2 e² e^{4𝔏₀} 𝔏₁^{2C_{𝔏₂}+2+C_W}`. -/
theorem arith_W_d2_div_xi_le :
    (p.W : ℝ) * p.d2 / p.problem.xi ^ 2 ≤
      2 * Real.exp 2 * Real.exp (4 * p.L0) * p.L1 ^ (2 * p.constants.CL2 + 2 + p.constants.CW) := by
  have hW := p.arith_W_lt
  have hd := p.arith_d2_sq_le
  have hx := p.arith_inv_xi_sq_le
  have hL1 := p.L1_pos
  have hd0 := p.d2_pos
  rw [div_eq_mul_one_div]
  have h1 : (p.W : ℝ) * p.d2 ≤ 2 * (p.L1 ^ p.constants.CW * p.d2 ^ 2) := by
    have := mul_le_mul_of_nonneg_right hW.le hd0.le
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : p.L1 ^ p.constants.CW * p.d2 ^ 2 ≤
      p.L1 ^ p.constants.CW * (Real.exp 2 * Real.exp (2 * p.L0) * p.L1 ^ (2 * p.constants.CL2 + 2)) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have h4 : (p.W : ℝ) * p.d2 ≤
      2 * (p.L1 ^ p.constants.CW * (Real.exp 2 * Real.exp (2 * p.L0) * p.L1 ^ (2 * p.constants.CL2 + 2))) :=
    h1.trans (by linarith)
  have h2 := mul_le_mul h4 hx (by positivity) (by positivity)
  refine h2.trans (le_of_eq ?_)
  have e4 : Real.exp (4 * p.L0) = Real.exp (2 * p.L0) * Real.exp (2 * p.L0) := by
    rw [← Real.exp_add]; ring_nf
  rw [e4, pow_add, pow_add]
  ring

end Common

end SqrtDiffusion.Parameters
