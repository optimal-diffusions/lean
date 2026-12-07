import SqrtDiffusion.Posterior.DirectComputedHull.Package

/-! # Margins of the direct certificate transfer and of the rounds induction, from the coarse scale only

Item (3) of `docs/implementation/T5-sched-calibration.md`.  The theorems `dirCert_positiveTested_of_scale` and
`dirProp_rounds_tested_of_scale` carry the numerical margins

* `hEc : h² E_c² ≤ b⁻³`,
* `hδ  : (e^{3h} - 1) E_c + r ≤ coarseTrajectoryDelta J b h L C_*`,
* `hrate : j₀ + 6 r √(11 κ L) + 2 r E_c ≤ 4/b`,

with `r = 2 C_* e^{c_ρ} J² h (2√(128 C(2) Q·12L) + 2E_c + ε_n)`, `Q = 16 J³/b`.  They follow from the constants-only
structure `CoarseTrajectoryScale J b d1 h L C_*` (`b = 𝔏₂`, `h L = b⁻⁴`, ..., `B(C_*) J³ ≤ b`) and three smallness
facts about the data: `E_c ≤ σ/b`, `ε_n ≤ σ` (`σ = √(L/b)`) and `j₀ ≤ 3/b`.  The algebra (see the note): with
`A = coarseTrajectoryA`, `2√(128 C(2) Q 12 L) = (A/54) J^{3/2} σ ≤ (A/54) J² σ`, hence `r ≤ A C_* J⁴ h σ/…`; and
`6√3 A C_* ≤ 2 B(C_*)`, `B(C_*) J³ ≤ b`.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

/-- The nodal-data bound `B = 2√(128 C(2) Q·12 L) + 2E_c + ε_n` of `dirRes_data_bound_of_previous` and the
displacement `r = 2 C_* e^{c_ρ} J² h B` of `dirProp_round_shift_le`, as one scalar. -/
def dirApproxShiftRadius (J : ℕ) (b h L Cstar cρ Ec εn : ℝ) : ℝ :=
  2 * Cstar * Real.exp cρ * (J : ℝ) ^ 2 * h *
    (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b * (12 * L)) +
      2 * Ec + εn)

theorem coarseTrajectoryA_ge : 6912 ≤ coarseTrajectoryA := by
  have h1 := one_le_interpolationRemainderConstant_two
  unfold coarseTrajectoryA
  have h2 : (1 : ℝ) ≤ Real.sqrt (6 * interpolationRemainderConstant 2) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 6 * interpolationRemainderConstant 2 by linarith)
    simpa using this
  nlinarith

namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem step_le_one : h ≤ 1 := by
  have h2 := p.step_square_plain
  have hb : 1 / b ^ 5 ≤ 1 := by
    have : (1 : ℝ) ≤ b ^ 5 := one_le_pow₀ p.large.le
    rw [div_le_one (by positivity)]
    exact this
  nlinarith [p.step_pos]

/-- `√(128 C(2) Q 12 L)` against `(A/108) J² σ`. -/
theorem shift_main_le :
    2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b * (12 * L)) ≤
      coarseTrajectoryA / 54 * (J : ℝ) ^ 2 * Real.sqrt (L / b) := by
  have hb := p.b_pos
  have hL := p.tolerance_pos
  have hJ : (1 : ℝ) ≤ J := le_trans (by norm_num) p.J_real
  have hC2 := one_le_interpolationRemainderConstant_two
  have hA2 : coarseTrajectoryA ^ 2 = 6912 ^ 2 * (6 * interpolationRemainderConstant 2) := by
    unfold coarseTrajectoryA
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hσ : Real.sqrt (L / b) ^ 2 = L / b := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ coarseTrajectoryA / 54 * (J : ℝ) ^ 2 * Real.sqrt (L / b) := by
    have := coarseTrajectoryA_ge
    positivity
  have hmain : 0 ≤ 2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b * (12 * L)) :=
    by positivity
  apply le_of_sq_le_sq _ hR
  have hR2 : (coarseTrajectoryA / 54 * (J : ℝ) ^ 2 * Real.sqrt (L / b)) ^ 2 =
      98304 * interpolationRemainderConstant 2 * (J : ℝ) ^ 4 * (L / b) := by
    rw [mul_pow, mul_pow, hσ, div_pow, hA2]; ring
  rw [hR2, mul_pow, Real.sq_sqrt (by unfold coarseTrajectoryQ; positivity)]
  have hJ3 : (J : ℝ) ^ 3 ≤ (J : ℝ) ^ 4 := pow_le_pow_right₀ hJ (by norm_num)
  calc (2 : ℝ) ^ 2 * (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b * (12 * L))
      = 98304 * interpolationRemainderConstant 2 * (J : ℝ) ^ 3 * (L / b) := by
        unfold coarseTrajectoryQ; field_simp; ring
    _ ≤ 98304 * interpolationRemainderConstant 2 * (J : ℝ) ^ 4 * (L / b) := by
        have : 0 ≤ 98304 * interpolationRemainderConstant 2 * (L / b) := by positivity
        nlinarith

/-- `6√3 A C_* ≤ 2 B(C_*)`. -/
theorem six_sqrt3_AC_le : 6 * Real.sqrt 3 * coarseTrajectoryA * Cstar ≤ 2 * coarseTrajectoryB Cstar := by
  have := (coarseTrajectoryB_terms p.auxiliary_nonneg).2.1
  linarith

/-- `b ≥ 8·10⁸ ≥ 16`. -/
theorem b_ge_sixteen : (16 : ℝ) ≤ b := by
  have := p.computed_big
  linarith

end CoarseTrajectoryScale

/-- The scalar core of `hrate`: pure real arithmetic, with `rr ≤ A C J⁴ h σ·A`-type input. -/
theorem dirApprox_rate_aux {A C B Jr b h L σ rr Ec j0 κ : ℝ} (hb : 16 ≤ b) (hJ : 2 ≤ Jr) (hJb : Jr ≤ b)
    (hB0 : 0 ≤ B) (hBJ : B * Jr ^ 3 ≤ b) (hAC : 6 * Real.sqrt 3 * A * C ≤ 2 * B) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hh : 0 < h) (hL : 0 < L) (hprod : h * L = 1 / b ^ 4) (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 = L / b)
    (hrr : rr ≤ A * (h * σ * C * Jr ^ 4)) (hEc0 : 0 ≤ Ec) (hEc : Ec ≤ σ / b)
    (hκ : κ ≤ 3 / 11) (hj0 : j0 ≤ 3 / b) :
    j0 + 6 * rr * Real.sqrt (11 * (κ * L)) + 2 * rr * Ec ≤ 4 / b := by
  have hb0 : 0 < b := by linarith
  have hJ0 : 0 < Jr := by linarith
  have hsq : Real.sqrt (11 * (κ * L)) ≤ Real.sqrt 3 * Real.sqrt L := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsqL : σ * Real.sqrt L ≤ L := by
    have h1 : (σ * Real.sqrt L) ^ 2 ≤ L ^ 2 := by
      rw [mul_pow, hσ, Real.sq_sqrt hL.le]
      have : L / b * L ≤ L * L := by
        have : L / b ≤ L := by rw [div_le_iff₀ hb0]; nlinarith
        exact mul_le_mul_of_nonneg_right this hL.le
      nlinarith
    exact le_of_sq_le_sq h1 hL.le
  set T := h * σ * C * Jr ^ 4 with hT
  have hT0 : 0 ≤ T := by positivity
  -- first term
  have hterm1 : 6 * rr * Real.sqrt (11 * (κ * L)) ≤ 2 / b ^ 2 := by
    have h1 : 6 * rr * Real.sqrt (11 * (κ * L)) ≤ 6 * (A * T) * (Real.sqrt 3 * Real.sqrt L) :=
      mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)
    have h2 : 6 * (A * T) * (Real.sqrt 3 * Real.sqrt L) =
        (6 * Real.sqrt 3 * A * C) * (h * (σ * Real.sqrt L) * Jr ^ 4) := by rw [hT]; ring
    have h3 : h * (σ * Real.sqrt L) * Jr ^ 4 ≤ (h * L) * Jr ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqL hh.le) (by positivity)
    have h4 : (6 * Real.sqrt 3 * A * C) * (h * (σ * Real.sqrt L) * Jr ^ 4) ≤
        (2 * B) * ((h * L) * Jr ^ 4) :=
      mul_le_mul hAC h3 (by positivity) (by linarith)
    have h5 : (2 * B) * ((h * L) * Jr ^ 4) ≤ 2 / b ^ 2 := by
      rw [hprod]
      have hJ4 : B * Jr ^ 4 ≤ b * Jr := by
        calc B * Jr ^ 4 = (B * Jr ^ 3) * Jr := by ring
          _ ≤ b * Jr := mul_le_mul_of_nonneg_right hBJ hJ0.le
      have e1 : (2 * B) * (1 / b ^ 4 * Jr ^ 4) = 2 * (B * Jr ^ 4) / b ^ 4 := by ring
      rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
      have h7 : b * Jr ≤ b * b := mul_le_mul_of_nonneg_left hJb hb0.le
      have h8 : 2 * (B * Jr ^ 4) ≤ 2 * (b * b) := by linarith
      have h9 : 2 * (B * Jr ^ 4) * b ^ 2 ≤ 2 * (b * b) * b ^ 2 :=
        mul_le_mul_of_nonneg_right h8 (by positivity)
      calc 2 * (B * Jr ^ 4) * b ^ 2 ≤ 2 * (b * b) * b ^ 2 := h9
        _ = 2 * b ^ 4 := by ring
    linarith
  have hterm2 : 2 * rr * Ec ≤ 1 / b ^ 4 := by
    have h1 : 2 * rr * Ec ≤ 2 * (A * T) * (σ / b) :=
      mul_le_mul (by linarith) hEc hEc0 (by positivity)
    have h3 : h * σ ^ 2 = 1 / b ^ 5 := by
      rw [hσ]
      have : h * (L / b) = (h * L) / b := by ring
      rw [this, hprod]; field_simp
    have h2 : 2 * (A * T) * (σ / b) = (2 * A * C) * (h * σ ^ 2 * Jr ^ 4) / b := by
      rw [hT]; ring
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h4 : (2 * A * C) ≤ B := by
      have h7 : 0 ≤ A * C := by positivity
      nlinarith
    have hJ4 : B * Jr ^ 4 ≤ b * Jr := by
      calc B * Jr ^ 4 = (B * Jr ^ 3) * Jr := by ring
        _ ≤ b * Jr := mul_le_mul_of_nonneg_right hBJ hJ0.le
    have hnum : (2 * A * C) * (h * σ ^ 2 * Jr ^ 4) ≤ b ^ 2 / b ^ 5 := by
      rw [h3]
      have e1 : (2 * A * C) * (1 / b ^ 5 * Jr ^ 4) = (2 * A * C * Jr ^ 4) / b ^ 5 := by ring
      rw [e1]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h8 : (2 * A * C) * Jr ^ 4 ≤ B * Jr ^ 4 := mul_le_mul_of_nonneg_right h4 (by positivity)
      have h7 : b * Jr ≤ b * b := mul_le_mul_of_nonneg_left hJb hb0.le
      have : b * b = b ^ 2 := by ring
      linarith
    calc 2 * rr * Ec ≤ 2 * (A * T) * (σ / b) := h1
      _ = (2 * A * C) * (h * σ ^ 2 * Jr ^ 4) / b := h2
      _ ≤ (b ^ 2 / b ^ 5) / b := div_le_div_of_nonneg_right hnum hb0.le
      _ = 1 / b ^ 4 := by field_simp
  have hb4 : 2 / b ^ 2 + 1 / b ^ 4 ≤ 1 / b := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hb0]
    have h1 : 16 * b ^ 2 ≤ b ^ 3 := by nlinarith [sq_nonneg b]
    nlinarith [pow_pos hb0 2, pow_pos hb0 3, pow_pos hb0 4, pow_pos hb0 5, pow_pos hb0 6]
  have h3b : 3 / b + 1 / b = 4 / b := by ring
  linarith [hterm1, hterm2, hb4, hj0]

/-- **The three margins from the scale.**  `σ = √(L/b)`; `E_c ≤ σ/b`, `ε_n ≤ σ`, `j₀ ≤ 3/b`, `0 ≤ c_ρ ≤ 1`,
`0 ≤ κ ≤ 3/11`, `32 ≤ C_*`. -/
theorem dirApprox_margins_of_scale {J : ℕ} {b d1 h L Cstar : ℝ}
    (p : CoarseTrajectoryScale J b d1 h L Cstar) {cρ κ Ec εn j0 : ℝ}
    (hC : 32 ≤ Cstar) (hcρ1 : cρ ≤ 1) (hκ : κ ≤ 3 / 11)
    (hEc0 : 0 ≤ Ec) (hεn0 : 0 ≤ εn)
    (hEc : Ec ≤ Real.sqrt (L / b) / b) (hεn : εn ≤ Real.sqrt (L / b)) (hj0 : j0 ≤ 3 / b) :
    h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3 ∧
    (Real.exp (3 * h) - 1) * Ec + dirApproxShiftRadius J b h L Cstar cρ Ec εn ≤
      coarseTrajectoryDelta J b h L Cstar ∧
    j0 + 6 * dirApproxShiftRadius J b h L Cstar cρ Ec εn * Real.sqrt (11 * (κ * L)) +
      2 * dirApproxShiftRadius J b h L Cstar cρ Ec εn * Ec ≤ 4 / b := by
  have hb := p.b_pos
  have hb16 := p.b_ge_sixteen
  have hL := p.tolerance_pos
  have hh := p.step_pos
  have hh1 := p.step_le_one
  have hJ2 : (2 : ℝ) ≤ J := p.J_real
  have hJ0 : (0 : ℝ) < J := by linarith
  have hA := coarseTrajectoryA_ge
  have hprod := p.product
  set σ := Real.sqrt (L / b) with hσdef
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = L / b := Real.sq_sqrt (by positivity)
  have hexp : Real.exp cρ ≤ 3 := by
    have h1 := Real.exp_le_exp.2 hcρ1
    have h2 := Real.exp_one_lt_d9
    linarith
  have hexp0 : 0 < Real.exp cρ := Real.exp_pos _
  -- the quantities
  set T := h * σ * Cstar * (J : ℝ) ^ 4 with hT
  have hT0 : 0 ≤ T := by positivity
  have hδeq : coarseTrajectoryDelta J b h L Cstar = coarseTrajectoryA * T := by
    unfold coarseTrajectoryDelta; rw [hT]; ring
  -- (h) bound on rr
  have hs0 := p.shift_main_le
  have hrr : dirApproxShiftRadius J b h L Cstar cρ Ec εn ≤ (coarseTrajectoryA / 9 + 9 / 2) * T := by
    unfold dirApproxShiftRadius
    have h1 : 2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b * (12 * L)) +
        2 * Ec + εn ≤ coarseTrajectoryA / 54 * (J : ℝ) ^ 2 * σ + 3 * σ := by
      have : Ec ≤ σ := hEc.trans (by
        rw [div_le_iff₀ hb]; nlinarith)
      linarith
    have h2 : 0 ≤ 2 * Cstar * Real.exp cρ * (J : ℝ) ^ 2 * h := by positivity
    calc 2 * Cstar * Real.exp cρ * (J : ℝ) ^ 2 * h *
          (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ J b * (12 * L)) +
            2 * Ec + εn)
        ≤ 2 * Cstar * Real.exp cρ * (J : ℝ) ^ 2 * h * (coarseTrajectoryA / 54 * (J : ℝ) ^ 2 * σ + 3 * σ) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ ≤ 2 * Cstar * 3 * (J : ℝ) ^ 2 * h * (coarseTrajectoryA / 54 * (J : ℝ) ^ 2 * σ + 3 * σ) := by
          have h3 : 0 ≤ coarseTrajectoryA / 54 * (J : ℝ) ^ 2 * σ + 3 * σ := by positivity
          have hk : 2 * Cstar * Real.exp cρ * (J : ℝ) ^ 2 * h ≤ 2 * Cstar * 3 * (J : ℝ) ^ 2 * h := by
            gcongr
          exact mul_le_mul_of_nonneg_right hk h3
      _ = (coarseTrajectoryA / 9) * T + 18 * (h * σ * Cstar * (J : ℝ) ^ 2) := by
          rw [hT]; ring
      _ ≤ (coarseTrajectoryA / 9 + 9 / 2) * T := by
          have : 18 * (h * σ * Cstar * (J : ℝ) ^ 2) ≤ 9 / 2 * T := by
            rw [hT]
            have hq : 0 ≤ h * σ * Cstar := by positivity
            have hJ4 : (J : ℝ) ^ 4 = (J : ℝ) ^ 2 * (J : ℝ) ^ 2 := by ring
            have hJ22 : (4 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
            have : h * σ * Cstar * (J : ℝ) ^ 4 = (h * σ * Cstar * (J : ℝ) ^ 2) * (J : ℝ) ^ 2 := by ring
            rw [this]
            have h5 : 0 ≤ h * σ * Cstar * (J : ℝ) ^ 2 := by positivity
            nlinarith
          linarith
  -- (e^{3h}-1) E_c
  have h3h := p.computed_three_h_le_log_two
  have hexp3 : Real.exp (3 * h) - 1 ≤ 6 * h := by
    have hle : Real.exp (3 * h) ≤ 2 := by
      calc Real.exp (3 * h) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h3h
        _ = 2 := Real.exp_log (by norm_num)
    have hpos : 0 < Real.exp (3 * h) := Real.exp_pos _
    have h1 := Real.add_one_le_exp (-(3 * h))
    have h2 : Real.exp (3 * h) * Real.exp (-(3 * h)) = 1 := by
      rw [← Real.exp_add]; simp
    have h8 := mul_le_mul_of_nonneg_left h1 hpos.le
    have h9 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 3 * h)
    nlinarith [h8, h9, h2]
  have hEcσ : Ec ≤ σ / b := hEc
  have hlow : (Real.exp (3 * h) - 1) * Ec ≤ T / 80 := by
    have h1 : (Real.exp (3 * h) - 1) * Ec ≤ 6 * h * (σ / b) := by
      have hx : 0 ≤ Real.exp (3 * h) - 1 := by
        have := Real.add_one_le_exp (3 * h); linarith
      exact mul_le_mul hexp3 hEcσ hEc0 (by positivity)
    have h2 : 6 * h * (σ / b) ≤ T / 80 := by
      rw [hT]
      have hq : 0 ≤ h * σ := by positivity
      have hJ4 : (16 : ℝ) ≤ (J : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hJ2 4
        norm_num at this; exact this
      have hcj : 32 * 16 ≤ Cstar * (J : ℝ) ^ 4 := mul_le_mul hC hJ4 (by norm_num) (by linarith)
      have h6b : 6 / b ≤ Cstar * (J : ℝ) ^ 4 / 80 := by
        have : 6 / b ≤ 1 := by rw [div_le_one hb]; linarith
        linarith
      calc 6 * h * (σ / b) = (h * σ) * (6 / b) := by ring
        _ ≤ (h * σ) * (Cstar * (J : ℝ) ^ 4 / 80) := mul_le_mul_of_nonneg_left h6b hq
        _ = h * σ * Cstar * (J : ℝ) ^ 4 / 80 := by ring
    linarith
  have hA0 : 0 ≤ coarseTrajectoryA := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- hEc margin
    have h1 : Ec ^ 2 ≤ (σ / b) ^ 2 := pow_le_pow_left₀ hEc0 hEc 2
    have h2 : (σ / b) ^ 2 = L / b ^ 3 := by
      rw [div_pow, hσ2]; field_simp
    have h3 : h ^ 2 * (L / b ^ 3) ≤ 1 / b ^ 3 := by
      have : h ^ 2 * (L / b ^ 3) = h * (h * L) / b ^ 3 := by ring
      rw [this, hprod]
      rw [div_le_div_iff_of_pos_right (by positivity)]
      have : h * (1 / b ^ 4) ≤ 1 := by
        have : (1 : ℝ) / b ^ 4 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ p.large.le
        calc h * (1 / b ^ 4) ≤ 1 * 1 := mul_le_mul hh1 this (by positivity) zero_le_one
          _ = 1 := one_mul 1
      exact this
    calc h ^ 2 * Ec ^ 2 ≤ h ^ 2 * (σ / b) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = h ^ 2 * (L / b ^ 3) := by rw [h2]
      _ ≤ _ := h3
  · rw [hδeq]
    have : (coarseTrajectoryA / 9 + 9 / 2) * T + T / 80 ≤ coarseTrajectoryA * T := by
      have := mul_nonneg (by linarith : 0 ≤ coarseTrajectoryA * (8 / 9) - 9 / 2 - 1 / 80) hT0
      linarith
    linarith
  · -- hrate
    have hrrA : dirApproxShiftRadius J b h L Cstar cρ Ec εn ≤ coarseTrajectoryA * T := by
      have : (coarseTrajectoryA / 9 + 9 / 2) * T ≤ coarseTrajectoryA * T := by
        have := mul_nonneg (by linarith : 0 ≤ coarseTrajectoryA * (8 / 9) - 9 / 2) hT0
        linarith
      linarith
    exact dirApprox_rate_aux hb16 hJ2 p.J_le_b (le_trans (by norm_num) (coarseTrajectoryB_one_le p.auxiliary_nonneg)) p.budget
      (by have := p.six_sqrt3_AC_le; linarith) hA0 (by linarith) hh hL p.product hσ0 hσ2
      hrrA hEc0 hEc hκ hj0

end SqrtDiffusion.Parameters
