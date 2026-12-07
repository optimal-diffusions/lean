import SqrtDiffusion.Parameters.RetainedCalibrationScales

/-! # Generic absorption lemmas and logarithmic bounds for the retained calibration

Two scalar mechanisms replace the manuscript's "compare powers of `𝔏₂`" argument
(Appendix `app:parameters`):

* `retainedCal_absorb`: a polynomial loss `K 𝔏₁^m` is absorbed by `X ≤ 𝔏₂^{-e}` once
  `m + 1 ≤ C_{𝔏₂} e` (`𝔏₂ = 𝔏₁^{C_{𝔏₂}}`) and `K ≤ θ 𝔏₁` (`𝔏₁ ≥ C_{𝔏₁}`): this is
  "`≲_log` becomes `≪_log` when `C_{𝔏₂}` and then `C_{𝔏₁}` are large".
* `retainedCal_log_budget`: `A + B log x ≤ θ x` for `x` above an explicit threshold: this is
  "`(𝔏₀ + C_{𝔏₂} log 𝔏₁)/𝔏₁` tends to zero as `C_{𝔏₁}` increases".  The proof is the one of
  `log_budget_of_lower_bounds` of `DirectCoarseResidualCalibration` (private there), reproved
  here to avoid its heavy import chain.

Also `J_val = ⌈C₀ 𝔏₁²⌉` and elementary logarithmic bounds of `𝔡₂`, `J`, `J_val`.
-/
noncomputable section
namespace SqrtDiffusion.Parameters

namespace Common

/-- `J_val = ⌈C₀ 𝔏₁²⌉` (Appendix `sec:validation-construction`). -/
def retainedCalJval (p : Common) : ℕ := ⌈p.constants.C0 * p.L1 ^ 2⌉₊

theorem retainedCal_Jval_bounds (p : Common) :
    p.constants.C0 * p.L1 ^ 2 ≤ (p.retainedCalJval : ℝ) ∧
      (p.retainedCalJval : ℝ) < p.constants.C0 * p.L1 ^ 2 + 1 := by
  have h0 := p.constants.one_le_C0
  have hL := p.one_lt_L1
  refine ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

theorem retainedCal_one_lt_C0_mul_L1_sq (p : Common) : 1 < p.constants.C0 * p.L1 ^ 2 := by
  have h0 := p.constants.one_le_C0
  have hL := p.one_lt_L1
  nlinarith

theorem retainedCal_two_le_Jval (p : Common) : 2 ≤ p.retainedCalJval := by
  have : 1 < p.retainedCalJval := Nat.lt_ceil.2 (by simpa using p.retainedCal_one_lt_C0_mul_L1_sq)
  omega

theorem retainedCal_Jval_le (p : Common) :
    (p.retainedCalJval : ℝ) ≤ 2 * (p.constants.C0 * p.L1 ^ 2) := by
  have := p.retainedCal_Jval_bounds.2
  have := p.retainedCal_one_lt_C0_mul_L1_sq
  linarith

theorem retainedCal_J_le (p : Common) : (p.J : ℝ) ≤ 2 * (p.constants.C0 * p.L1) := by
  have := p.J_bounds.2
  have h0 := p.constants.one_le_C0
  have hL := p.one_lt_L1
  nlinarith

theorem retainedCal_one_le_J (p : Common) : (1 : ℝ) ≤ p.J := by exact_mod_cast p.J_pos

/-- `(𝔏₁/2) J ≤ J_val`: with `J ≤ 2 C₀ 𝔏₁` and `J_val ≥ C₀ 𝔏₁²`; the last inequality of
`eq:validation-node-margin`. -/
theorem retainedCal_half_L1_mul_J_le_Jval (p : Common) :
    p.L1 / 2 * (p.J : ℝ) ≤ p.retainedCalJval := by
  have h1 := p.retainedCal_J_le
  have h2 := p.retainedCal_Jval_bounds.1
  have hL := p.L1_pos
  nlinarith

theorem retainedCal_half_L1_le_Jval_div_J (p : Common) :
    p.L1 / 2 ≤ (p.retainedCalJval : ℝ) / p.J := by
  have hJ : (0 : ℝ) < p.J := by exact_mod_cast p.J_pos
  rw [le_div_iff₀ hJ]
  exact p.retainedCal_half_L1_mul_J_le_Jval

/-- `log J_val ≤ J_val ≤ 2 C₀ 𝔏₁²`. -/
theorem retainedCal_log_Jval_le (p : Common) :
    Real.log (p.retainedCalJval : ℝ) ≤ 2 * (p.constants.C0 * p.L1 ^ 2) := by
  have hJ : (0 : ℝ) < p.retainedCalJval := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) p.retainedCal_two_le_Jval
  have := Real.log_le_sub_one_of_pos hJ
  linarith [p.retainedCal_Jval_le]

theorem retainedCal_Jval_pos (p : Common) : (0 : ℝ) < p.retainedCalJval := by
  exact_mod_cast lt_of_lt_of_le (by norm_num) p.retainedCal_two_le_Jval

theorem retainedCal_log_Jval_nonneg (p : Common) : 0 ≤ Real.log (p.retainedCalJval : ℝ) := by
  apply Real.log_nonneg
  have : (2 : ℝ) ≤ p.retainedCalJval := by exact_mod_cast p.retainedCal_two_le_Jval
  linarith

/-- `L1 = C_{𝔏₁} 𝔏₀`, i.e. `𝔏₀ = 𝔏₁ / C_{𝔏₁}`. -/
theorem retainedCal_L0_eq (p : Common) : p.L0 = p.L1 / p.constants.CL1 := by
  have h : p.constants.CL1 ≠ 0 := by linarith [p.constants.one_le_CL1]
  unfold L1
  field_simp

theorem retainedCal_log_L2 (p : Common) :
    Real.log p.L2 = p.constants.CL2 * Real.log p.L1 := by
  rw [L2, Real.log_pow]

/-- `log 𝔡₂ ≤ 𝔏₀ + 1 + (C_{𝔏₂} + 1) log 𝔏₁` (the display of Appendix `app:parameters`
before `eq:validation-node-margin`, with an explicit constant). -/
theorem retainedCal_log_d2_le (p : Common) :
    Real.log p.d2 ≤ p.L0 + 1 + ((p.constants.CL2 : ℝ) + 1) * Real.log p.L1 := by
  have hL1 := p.L1_pos
  have h1 : Real.log p.d1 ≤ Real.log p.problem.d + Real.log (1 + p.L1) := by
    have h := Real.log_le_log p.d1_pos p.reservation_d1_le
    rwa [Real.log_mul (ne_of_gt p.reservation_d_pos)
      (ne_of_gt (show 0 < 1 + p.L1 by linarith))] at h
  have hd := p.reservation_log_inputs.1
  have h2 : Real.log (1 + p.L1) ≤ 1 + Real.log p.L1 := by
    have h := Real.log_le_log (by linarith) (show 1 + p.L1 ≤ 2 * p.L1 by linarith [p.one_lt_L1])
    rw [Real.log_mul (by norm_num) (ne_of_gt hL1)] at h
    have h2 : Real.log 2 ≤ (1 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this ⊢
      exact this
    linarith
  rw [d2, Real.log_mul (ne_of_gt p.L2_pos) (ne_of_gt p.d1_pos), p.retainedCal_log_L2]
  linarith

theorem retainedCal_log_L1_nonneg (p : Common) : 0 ≤ Real.log p.L1 :=
  Real.log_nonneg p.one_lt_L1.le

/-! ### Absorbing polynomial losses -/

theorem retainedCal_L1_pow_le_L2_pow (p : Common) {a b : ℕ} (hab : a ≤ p.constants.CL2 * b) :
    p.L1 ^ a ≤ p.L2 ^ b := by
  rw [L2, ← pow_mul]
  exact pow_le_pow_right₀ p.one_lt_L1.le hab

/-- **`≲_log` becomes `≪_log`.**  If `0 ≤ X ≤ 𝔏₂^{-e}` with `e ≥ 1`, then the loss `K 𝔏₁^m` is
absorbed as soon as `m + 1 ≤ C_{𝔏₂} e` and `K ≤ θ 𝔏₁`. -/
theorem retainedCal_absorb (p : Common) {X K θ : ℝ} {e m : ℕ} (hX0 : 0 ≤ X)
    (hX : X ≤ 1 / p.L2 ^ e) (hm : m + 1 ≤ p.constants.CL2 * e) (hθ : 0 < θ)
    (hK : K ≤ θ * p.L1) : K * p.L1 ^ m * X ≤ θ := by
  have hL1 := p.L1_pos
  have hL2e : 0 < p.L2 ^ e := pow_pos p.L2_pos e
  have hpow : p.L1 ^ (m + 1) ≤ p.L2 ^ e := p.retainedCal_L1_pow_le_L2_pow hm
  have hnn : 0 ≤ p.L1 ^ m * X := by positivity
  have h1 : K * p.L1 ^ m * X ≤ (θ * p.L1) * (p.L1 ^ m * X) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hK hnn
  have h2 : p.L1 ^ (m + 1) * X ≤ 1 := by
    calc p.L1 ^ (m + 1) * X ≤ p.L2 ^ e * (1 / p.L2 ^ e) :=
          mul_le_mul hpow hX hX0 hL2e.le
      _ = 1 := by field_simp
  calc K * p.L1 ^ m * X ≤ (θ * p.L1) * (p.L1 ^ m * X) := h1
    _ = θ * (p.L1 ^ (m + 1) * X) := by ring
    _ ≤ θ * 1 := mul_le_mul_of_nonneg_left h2 hθ.le
    _ = θ := mul_one _

/-- The same with a target power: `X ≤ 𝔏₂^{-(e'+e)}` gives `K 𝔏₁^m X ≤ θ/𝔏₂^{e'}`. -/
theorem retainedCal_absorb_pow (p : Common) {X K θ : ℝ} {e e' m : ℕ} (hX0 : 0 ≤ X)
    (hX : X ≤ 1 / p.L2 ^ (e' + e)) (hm : m + 1 ≤ p.constants.CL2 * e) (hθ : 0 < θ)
    (hK : K ≤ θ * p.L1) : K * p.L1 ^ m * X ≤ θ / p.L2 ^ e' := by
  have hL2 : 0 < p.L2 ^ e' := pow_pos p.L2_pos e'
  by_cases he : e = 0
  · subst he
    simp at hm
  have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.2 he
  have h := p.retainedCal_absorb (X := X * p.L2 ^ e') (K := K) (θ := θ) (e := e) (m := m)
    (by positivity) (by
      have : X * p.L2 ^ e' ≤ 1 / p.L2 ^ (e' + e) * p.L2 ^ e' :=
        mul_le_mul_of_nonneg_right hX hL2.le
      calc X * p.L2 ^ e' ≤ 1 / p.L2 ^ (e' + e) * p.L2 ^ e' := this
        _ = 1 / p.L2 ^ e := by rw [pow_add]; field_simp) hm hθ hK
  rw [le_div_iff₀ hL2]
  calc K * p.L1 ^ m * X * p.L2 ^ e' = K * p.L1 ^ m * (X * p.L2 ^ e') := by ring
    _ ≤ θ := h

/-- Square-root version: `K 𝔏₁^m ≤ θ √𝔏₂` once `2 (m + 1) ≤ C_{𝔏₂}` and `K ≤ θ 𝔏₁`
(`𝔏₂^{-1/2} ≪_log 1`). -/
theorem retainedCal_absorb_sqrt (p : Common) {K θ : ℝ} {m : ℕ} (hθ : 0 < θ)
    (hm : 2 * (m + 1) ≤ p.constants.CL2) (hK : K ≤ θ * p.L1) :
    K * p.L1 ^ m ≤ θ * Real.sqrt p.L2 := by
  have hL1 := p.L1_pos
  have h1 : K * p.L1 ^ m ≤ (θ * p.L1) * p.L1 ^ m :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have h2 : p.L1 ^ (m + 1) ≤ Real.sqrt p.L2 := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    have := p.retainedCal_L1_pow_le_L2_pow (a := (m + 1) * 2) (b := 1) (by omega)
    simpa using this
  calc K * p.L1 ^ m ≤ (θ * p.L1) * p.L1 ^ m := h1
    _ = θ * p.L1 ^ (m + 1) := by ring
    _ ≤ θ * Real.sqrt p.L2 := mul_le_mul_of_nonneg_left h2 hθ.le

end Common

/-- **Logarithmic budget** (reproved from `log_budget_of_lower_bounds` of
`DirectCoarseResidualCalibration`): `A + B log x ≤ θ x` as soon as `x ≥ 1`,
`x ≥ 2A/θ` and `x ≥ (4B/θ)²`. -/
theorem retainedCal_log_budget {A B θ x : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) (hx : 1 ≤ x)
    (ha : 2 * A / θ ≤ x) (hb : (4 * B / θ) ^ 2 ≤ x) : A + B * Real.log x ≤ θ * x := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≤ 2 * Real.sqrt x := by
    have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    rw [Real.log_sqrt hx0.le] at hh
    linarith
  have hroot : 4 * B / θ ≤ Real.sqrt x := by
    have hq : 0 ≤ 4 * B / θ := by positivity
    nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
  have hA' : A ≤ θ * x / 2 := by
    have ha' := (div_le_iff₀ hθ).mp ha
    nlinarith
  have hB' : B ≤ θ * Real.sqrt x / 4 := by
    have hb' := (div_le_iff₀ hθ).mp hroot
    nlinarith
  have hBlog : B * Real.log x ≤ θ * x / 2 := by
    calc _ ≤ B * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog hB
         _ = 2 * Real.sqrt x * B := by ring
         _ ≤ 2 * Real.sqrt x * (θ * Real.sqrt x / 4) :=
            mul_le_mul_of_nonneg_left hB' (by positivity)
         _ = θ * (Real.sqrt x) ^ 2 / 2 := by ring
         _ = θ * x / 2 := by rw [Real.sq_sqrt hx0.le]
  linarith

end SqrtDiffusion.Parameters
