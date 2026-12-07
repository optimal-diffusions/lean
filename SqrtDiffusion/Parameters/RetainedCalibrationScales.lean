import SqrtDiffusion.Parameters.InitialVirtualCalibration
import SqrtDiffusion.Parameters.ReservationScaleBounds

/-! # Exact scale relations of the retained approximate-score schedule

Manuscript: `main_upper_v2.tex`, `eq:schedule` (2095ff) and Appendix `app:parameters`
("Geometry and test margins", "Precision and estimate errors", "Reverse SDE step").

Everything here is an identity or an explicit power-of-`L2` inequality for the
retained `ReferenceSchedule`, using only the elementary ranges of `Constants` and
`ProblemData` and the schedule's own `0 ≤ √dstar ≤ n0 ≤ dstar`.  No free analysis
constant occurs: the `≲_log`/`≪_log` conversions are in `RetainedCalibration.lean`.

All lemmas that involve a step `h` assume `0 < h` and `h ≤ hC`, where `hC` is the
root-interval length: every interval of the grid is at most `hC` long (if `hC < hF`
all intervals are fine, of length `hC` or shorter boundary intervals).  Coarse
intervals are `hF < h ≤ hC`, fine intervals `h ≤ hF`.

`E_h = √c_a ε_h / L2` is the estimate-error allowance (Appendix `sec:local-posterior`
defines it; manuscript text after `eq:schedule`).
-/
noncomputable section
namespace SqrtDiffusion.Parameters

namespace ReferenceSchedule
variable {c : Constants} {data : ProblemData}

/-- The estimate-error allowance `E_h = √c_a ε_h / 𝔏₂` (Section 8.1 of the manuscript). -/
def retainedCalE (p : ReferenceSchedule c data) (h : ℝ) : ℝ :=
  Real.sqrt c.ca * p.epsilon h / p.common.L2

/-! ### The base scales -/

theorem retainedCal_one_le_n0 (p : ReferenceSchedule c data) : 1 ≤ p.n0 :=
  (Real.one_le_sqrt.mpr data.one_le_dstar).trans p.sqrt_dstar_le

theorem retainedCal_n0_add_L1_le_d1 (p : ReferenceSchedule c data) :
    p.n0 + p.common.L1 ≤ p.common.d1 := by
  change p.n0 + p.common.L1 ≤ data.dstar + p.common.L1
  linarith [p.n0_le_dstar]

theorem retainedCal_one_le_n0_add_L1 (p : ReferenceSchedule c data) : 1 ≤ p.n0 + p.common.L1 := by
  linarith [p.retainedCal_one_le_n0, p.common.L1_pos]

/-- `d₁ ≤ (n₀ + 𝔏₁)²`, since `√dstar ≤ n₀`. -/
theorem retainedCal_d1_le_sq (p : ReferenceSchedule c data) :
    p.common.d1 ≤ (p.n0 + p.common.L1) ^ 2 :=
  p.initial_width_sq_ge_d1 p.common.one_lt_L1.le

theorem retainedCal_eta_mul_d2 (p : ReferenceSchedule c data) :
    p.eta * p.common.d2 = p.n0 + p.common.L1 := by
  unfold eta
  field_simp [p.common.d2_pos.ne']

/-- `η ≤ 𝔏₂⁻¹` (Appendix `app:parameters`, display after `eq:base-parameters`). -/
theorem retainedCal_eta_le_inv_L2 (p : ReferenceSchedule c data) : p.eta ≤ 1 / p.common.L2 := by
  have h1 := p.retainedCal_n0_add_L1_le_d1
  have hL := p.common.L2_pos
  have hd1 := p.common.d1_pos
  unfold eta
  rw [div_le_div_iff₀ p.common.d2_pos hL]
  change (p.n0 + p.common.L1) * p.common.L2 ≤ 1 * (p.common.L2 * p.common.d1)
  nlinarith

theorem retainedCal_hC_mul (p : ReferenceSchedule c data) :
    (p.n0 + p.common.L1) * p.hC = 1 / p.common.L2 ^ 7 := by
  have h1 := p.retainedCal_one_le_n0_add_L1
  unfold hC
  field_simp [p.common.L2_pos.ne']

theorem retainedCal_hF_mul_d2 (p : ReferenceSchedule c data) :
    p.hF * p.common.d2 = 1 / p.common.L2 ^ 4 := by
  unfold hF
  field_simp [p.common.L2_pos.ne', p.common.d2_pos.ne']

theorem retainedCal_hF_mul_d1 (p : ReferenceSchedule c data) :
    p.hF * p.common.d1 = 1 / p.common.L2 ^ 5 := by
  have h := p.retainedCal_hF_mul_d2
  have hL := p.common.L2_pos
  have h2 : p.common.d2 = p.common.L2 * p.common.d1 := rfl
  rw [h2] at h
  field_simp at h ⊢
  nlinarith [h]

theorem retainedCal_hC_le_one (p : ReferenceSchedule c data) : p.hC ≤ 1 := by
  have h1 := p.retainedCal_one_le_n0_add_L1
  have hL : 1 ≤ p.common.L2 ^ 7 := one_le_pow₀ p.common.one_lt_L2.le
  unfold hC
  rw [div_le_one (by positivity)]
  nlinarith

theorem retainedCal_hC_le_inv_L2_pow (p : ReferenceSchedule c data) : p.hC ≤ 1 / p.common.L2 ^ 7 := by
  have h := p.retainedCal_hC_mul
  have h1 := p.retainedCal_one_le_n0_add_L1
  have hC := p.hC_pos
  nlinarith

/-- `(n₀ + 𝔏₁) h̄ ≤ 𝔏₂⁻⁵` for every interval. -/
theorem retainedCal_n0L1_mul_barH_le (p : ReferenceSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    (p.n0 + p.common.L1) * p.barH h ≤ 1 / p.common.L2 ^ 5 := by
  have h1 := p.retainedCal_one_le_n0_add_L1
  have hL := p.common.one_lt_L2
  have h57 : 1 / p.common.L2 ^ 7 ≤ 1 / p.common.L2 ^ 5 :=
    one_div_le_one_div_of_le (pow_pos p.common.L2_pos 5)
      (pow_le_pow_right₀ hL.le (by decide : 5 ≤ 7))
  unfold barH
  rcases le_total h p.hF with hf | hf
  · rw [max_eq_right hf]
    have := p.retainedCal_hF_mul_d1
    nlinarith [p.retainedCal_n0_add_L1_le_d1, p.hF_pos]
  · rw [max_eq_left hf]
    have := p.retainedCal_hC_mul
    nlinarith [mul_le_mul_of_nonneg_left hhi (by linarith : 0 ≤ p.n0 + p.common.L1)]

theorem retainedCal_eta_mul_barH_mul_d2_le (p : ReferenceSchedule c data) {h : ℝ}
    (hhi : h ≤ p.hC) : p.eta * p.barH h * p.common.d2 ≤ 1 / p.common.L2 ^ 5 := by
  have := p.retainedCal_n0L1_mul_barH_le hhi
  have e := p.retainedCal_eta_mul_d2
  calc _ = (p.eta * p.common.d2) * p.barH h := by ring
    _ = _ := by rw [e]
    _ ≤ _ := this

/-- `η h 𝔡₂ ≤ 𝔏₂⁻⁷` on every interval (Appendix `app:parameters`, "Reverse SDE step"). -/
theorem retainedCal_eta_mul_h_mul_d2_le (p : ReferenceSchedule c data) {h : ℝ}
    (hhi : h ≤ p.hC) : p.eta * h * p.common.d2 ≤ 1 / p.common.L2 ^ 7 := by
  have e := p.retainedCal_eta_mul_d2
  have hm := mul_le_mul_of_nonneg_left hhi (by linarith [p.retainedCal_one_le_n0_add_L1] :
    0 ≤ p.n0 + p.common.L1)
  calc _ = (p.eta * p.common.d2) * h := by ring
    _ = (p.n0 + p.common.L1) * h := by rw [e]
    _ ≤ (p.n0 + p.common.L1) * p.hC := hm
    _ = _ := p.retainedCal_hC_mul

/-- `η hC 𝔡₂ = 𝔏₂⁻⁷` (equality at the root length). -/
theorem retainedCal_eta_mul_hC_mul_d2 (p : ReferenceSchedule c data) :
    p.eta * p.hC * p.common.d2 = 1 / p.common.L2 ^ 7 := by
  calc _ = (p.eta * p.common.d2) * p.hC := by ring
    _ = _ := by rw [p.retainedCal_eta_mul_d2, p.retainedCal_hC_mul]

/-- `h² 𝔡₂ ≤ 𝔏₂⁻¹³` for every step `h ≤ h_c` (the manuscript states `𝔏₂⁻¹²`). -/
theorem retainedCal_h_sq_mul_d2_le (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 ≤ h)
    (hhi : h ≤ p.hC) : h ^ 2 * p.common.d2 ≤ 1 / p.common.L2 ^ 13 := by
  have h14 := p.initial_step_sq_mul_d1_le_fourteen p.common.one_lt_L1.le hh hhi
  have hL := p.common.L2_pos
  have h2 : p.common.d2 = p.common.L2 * p.common.d1 := rfl
  rw [h2]
  calc h ^ 2 * (p.common.L2 * p.common.d1) = p.common.L2 * (h ^ 2 * p.common.d1) := by ring
    _ ≤ p.common.L2 * (1 / p.common.L2 ^ 14) := mul_le_mul_of_nonneg_left h14 hL.le
    _ = 1 / p.common.L2 ^ 13 := by field_simp

/-! ### The local tolerance -/

theorem retainedCal_barH_mul_tolerance (p : ReferenceSchedule c data) (h : ℝ) :
    p.barH h * p.tolerance h = 1 / p.common.L2 ^ 4 := by
  have hb : 0 < max h p.hF := p.barH_pos h
  have hL := p.common.L2_pos
  unfold tolerance localTolerance barH
  field_simp

theorem retainedCal_tolerance_le_d2 (p : ReferenceSchedule c data) (h : ℝ) :
    p.tolerance h ≤ p.common.d2 := by
  have e := p.retainedCal_barH_mul_tolerance h
  have e2 := p.retainedCal_hF_mul_d2
  have hb : p.hF ≤ p.barH h := le_max_right _ _
  have ht := p.tolerance_pos h
  have hd := p.common.d2_pos
  by_contra hcon
  replace hcon := not_le.1 hcon
  have : p.barH h * p.tolerance h > p.hF * p.common.d2 := by
    calc p.hF * p.common.d2 ≤ p.barH h * p.common.d2 :=
          mul_le_mul_of_nonneg_right hb hd.le
      _ < p.barH h * p.tolerance h := mul_lt_mul_of_pos_left hcon (p.barH_pos h)
  linarith

/-- `L_h ≥ 1` on every interval: `h̄ ≤ 𝔏₂⁻⁵`. -/
theorem retainedCal_one_le_tolerance (p : ReferenceSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    1 ≤ p.tolerance h := by
  have e := p.retainedCal_barH_mul_tolerance h
  have hn := p.retainedCal_n0L1_mul_barH_le hhi
  have h1 := p.retainedCal_one_le_n0_add_L1
  have hL := p.common.one_lt_L2
  have hb := p.barH_pos h
  have hL5 : 0 < p.common.L2 ^ 5 := pow_pos p.common.L2_pos 5
  have hL4 : 0 < p.common.L2 ^ 4 := pow_pos p.common.L2_pos 4
  have hbd : p.barH h ≤ 1 / p.common.L2 ^ 5 := by
    have := mul_le_mul_of_nonneg_right h1 hb.le
    linarith
  by_contra hcon
  replace hcon := not_le.1 hcon
  have : p.barH h * p.tolerance h < p.barH h * 1 := mul_lt_mul_of_pos_left hcon hb
  have h45 : 1 / p.common.L2 ^ 4 ≤ p.barH h := by
    rw [e] at this
    linarith
  have : 1 / p.common.L2 ^ 4 ≤ 1 / p.common.L2 ^ 5 := h45.trans hbd
  rw [div_le_div_iff₀ hL4 hL5] at this
  have h45' : p.common.L2 ^ 4 ≤ p.common.L2 ^ 5 := by nlinarith
  have : p.common.L2 ^ 5 ≤ p.common.L2 ^ 4 := by nlinarith
  have hl : p.common.L2 ^ 4 < p.common.L2 ^ 5 :=
    pow_lt_pow_right₀ hL (by decide : 4 < 5)
  linarith

/-- On every interval `h̄ ≤ η`, so `ε_h ≥ 𝔏₂⁻²`. -/
theorem retainedCal_barH_le_eta (p : ReferenceSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    p.barH h ≤ p.eta := by
  have h1 := p.retainedCal_one_le_n0_add_L1
  have hL := p.common.one_lt_L2
  have hd1 := p.common.d1_pos
  have hd1s := p.retainedCal_d1_le_sq
  have hL6 : 1 ≤ p.common.L2 ^ 6 := one_le_pow₀ hL.le
  have hL4 : 1 ≤ p.common.L2 ^ 4 := one_le_pow₀ hL.le
  unfold barH
  apply max_le
  · refine hhi.trans ?_
    unfold hC eta
    change 1 / ((p.n0 + p.common.L1) * p.common.L2 ^ 7) ≤ (p.n0 + p.common.L1) / (p.common.L2 * p.common.d1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL7 : p.common.L2 ≤ p.common.L2 ^ 7 := by
      calc p.common.L2 = p.common.L2 ^ 1 := (pow_one _).symm
        _ ≤ p.common.L2 ^ 7 := pow_le_pow_right₀ hL.le (by decide)
    have a1 : 1 * (p.common.L2 * p.common.d1) ≤ p.common.d1 * p.common.L2 ^ 7 := by
      nlinarith
    have a2 : p.common.d1 * p.common.L2 ^ 7 ≤ (p.n0 + p.common.L1) ^ 2 * p.common.L2 ^ 7 :=
      mul_le_mul_of_nonneg_right hd1s (by positivity)
    calc 1 * (p.common.L2 * p.common.d1) ≤ (p.n0 + p.common.L1) ^ 2 * p.common.L2 ^ 7 := a1.trans a2
      _ = _ := by ring
  · unfold hF eta
    change 1 / (p.common.L2 ^ 4 * (p.common.L2 * p.common.d1)) ≤ (p.n0 + p.common.L1) / (p.common.L2 * p.common.d1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq : 1 ≤ (p.n0 + p.common.L1) * p.common.L2 ^ 4 := by nlinarith
    have hp : 0 < p.common.L2 * p.common.d1 := mul_pos p.common.L2_pos hd1
    calc 1 * (p.common.L2 * p.common.d1) ≤ ((p.n0 + p.common.L1) * p.common.L2 ^ 4) * (p.common.L2 * p.common.d1) := by nlinarith
      _ = _ := by ring

theorem retainedCal_epsilon_sq_ge (p : ReferenceSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    1 / p.common.L2 ^ 4 ≤ p.epsilon h ^ 2 := by
  rw [p.epsilon_sq h, ← p.retainedCal_barH_mul_tolerance h]
  exact mul_le_mul_of_nonneg_right (p.retainedCal_barH_le_eta hhi) (p.tolerance_pos h).le

/-- `ε_h ≥ 𝔏₂⁻²` on every interval: reciprocals of tolerances are polynomial in `𝔏₂`. -/
theorem retainedCal_inv_sq_le_epsilon (p : ReferenceSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    1 / p.common.L2 ^ 2 ≤ p.epsilon h := by
  apply le_of_sq_le_sq _ (p.epsilon_pos h).le
  have := p.retainedCal_epsilon_sq_ge hhi
  calc (1 / p.common.L2 ^ 2) ^ 2 = 1 / p.common.L2 ^ 4 := by
        rw [div_pow, ← pow_mul]; norm_num
    _ ≤ _ := this

theorem retainedCal_epsilon_sq_le_d2 (p : ReferenceSchedule c data) (h : ℝ) :
    p.epsilon h ^ 2 ≤ p.eta * p.common.d2 := by
  rw [p.epsilon_sq h]
  exact mul_le_mul_of_nonneg_left (p.retainedCal_tolerance_le_d2 h) p.eta_pos.le

theorem retainedCal_epsilon_sq_le_n0_add_L1 (p : ReferenceSchedule c data) (h : ℝ) :
    p.epsilon h ^ 2 ≤ p.n0 + p.common.L1 := by
  have := p.retainedCal_epsilon_sq_le_d2 h
  rwa [p.retainedCal_eta_mul_d2] at this

theorem retainedCal_epsilon_le_sqrt_d2 (p : ReferenceSchedule c data) (h : ℝ) :
    p.epsilon h ≤ Real.sqrt p.common.d2 := by
  apply Real.le_sqrt_of_sq_le
  refine (p.retainedCal_epsilon_sq_le_n0_add_L1 h).trans ?_
  have := p.retainedCal_n0_add_L1_le_d1
  have h2 : p.common.d1 ≤ p.common.d2 := by
    have := p.common.one_lt_L2
    have := p.common.d1_pos
    change p.common.d1 ≤ p.common.L2 * p.common.d1
    nlinarith
  linarith

/-! ### The estimate-error allowance `E_h` -/

theorem retainedCal_E_nonneg (p : ReferenceSchedule c data) (h : ℝ) : 0 ≤ p.retainedCalE h := by
  unfold retainedCalE
  have := p.epsilon_pos h
  have := p.common.L2_pos
  positivity

theorem retainedCal_E_pos (p : ReferenceSchedule c data) (h : ℝ) : 0 < p.retainedCalE h := by
  unfold retainedCalE
  have := p.epsilon_pos h
  have := p.common.L2_pos
  have := c.ca_pos
  positivity

theorem retainedCal_E_sq (p : ReferenceSchedule c data) (h : ℝ) :
    p.retainedCalE h ^ 2 = c.ca * p.eta * p.tolerance h / p.common.L2 ^ 2 := by
  unfold retainedCalE
  rw [div_pow, mul_pow, Real.sq_sqrt c.ca_pos.le, p.epsilon_sq h]
  ring

theorem retainedCal_sqrt_ca_le_one : Real.sqrt c.ca ≤ 1 := by
  have h := c.ca_lt_tenth
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith

/-- `E_h/ε_h = √c_a/𝔏₂ ≤ 𝔏₂⁻¹`. -/
theorem retainedCal_E_le (p : ReferenceSchedule c data) (h : ℝ) :
    p.retainedCalE h ≤ p.epsilon h / p.common.L2 := by
  unfold retainedCalE
  have := p.epsilon_pos h
  have hL := p.common.L2_pos
  apply div_le_div_of_nonneg_right _ hL.le
  nlinarith [retainedCal_sqrt_ca_le_one (c := c)]

theorem retainedCal_E_mul_L2 (p : ReferenceSchedule c data) (h : ℝ) :
    p.retainedCalE h * p.common.L2 = Real.sqrt c.ca * p.epsilon h := by
  unfold retainedCalE
  field_simp [p.common.L2_pos.ne']

/-! ### Precision -/

theorem retainedCal_precision_mul_tolerance_sq (p : ReferenceSchedule c data) (h : ℝ) :
    p.precision h * p.tolerance h ^ 2 = p.retainedCalE h ^ 2 / p.common.L2 ^ 2 := by
  have e := p.retainedCal_barH_mul_tolerance h
  rw [p.retainedCal_E_sq h]
  unfold precision
  have hL := p.common.L2_pos
  calc c.ca * p.eta * p.barH h * p.tolerance h ^ 2
      = c.ca * p.eta * p.tolerance h * (p.barH h * p.tolerance h) := by ring
    _ = c.ca * p.eta * p.tolerance h * (1 / p.common.L2 ^ 4) := by rw [e]
    _ = _ := by field_simp

/-- `√a_h L_h = E_h/𝔏₂`, so `√a_h L_h / E_h = 𝔏₂⁻¹` (Appendix `app:parameters`,
"Precision and estimate errors"; also the identity in `eq:prescribed-score-error`). -/
theorem retainedCal_sqrt_precision_mul_tolerance (p : ReferenceSchedule c data) (h : ℝ) :
    Real.sqrt (p.precision h) * p.tolerance h = p.retainedCalE h / p.common.L2 := by
  have hp := p.precision_pos h
  have ht := p.tolerance_pos h
  have hE := p.retainedCal_E_nonneg h
  have hL := p.common.L2_pos
  apply (sq_eq_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt hp.le, p.retainedCal_precision_mul_tolerance_sq h, div_pow]

/-- `h E_h/√a_h ≤ 𝔏₂⁻³` (here `h ≤ h̄`). -/
theorem retainedCal_h_mul_E_le (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 ≤ h) :
    h * p.retainedCalE h ≤ Real.sqrt (p.precision h) / p.common.L2 ^ 3 := by
  have hL := p.common.L2_pos
  have hL3 : 0 < p.common.L2 ^ 3 := pow_pos hL 3
  rw [le_div_iff₀ hL3]
  apply Real.le_sqrt_of_sq_le
  have e := p.retainedCal_barH_mul_tolerance h
  have hbh : h ≤ p.barH h := le_max_left _ _
  have hb := p.barH_pos h
  have ht := p.tolerance_pos h
  have hE := p.retainedCal_E_sq h
  have hca := c.ca_pos
  have hη := p.eta_pos
  -- (h E L2^3)^2 = ca η h² tol L2^4  ≤ ca η barH = precision
  have h1 : (h * p.retainedCalE h * p.common.L2 ^ 3) ^ 2 =
      c.ca * p.eta * (h ^ 2 * p.tolerance h * p.common.L2 ^ 4) := by
    calc (h * p.retainedCalE h * p.common.L2 ^ 3) ^ 2
        = h ^ 2 * p.retainedCalE h ^ 2 * p.common.L2 ^ 6 := by ring
      _ = _ := by rw [hE]; field_simp
  rw [h1]
  unfold precision
  change _ ≤ c.ca * p.eta * p.barH h
  have h2 : h ^ 2 * p.tolerance h * p.common.L2 ^ 4 ≤ p.barH h := by
    have : p.tolerance h * p.common.L2 ^ 4 = 1 / p.barH h := by
      field_simp
      have := e
      field_simp at this
      nlinarith [this]
    calc h ^ 2 * p.tolerance h * p.common.L2 ^ 4 = h ^ 2 * (p.tolerance h * p.common.L2 ^ 4) := by ring
      _ = h ^ 2 / p.barH h := by rw [this]; ring
      _ ≤ p.barH h := by
        rw [div_le_iff₀ hb]
        nlinarith
  nlinarith [mul_pos hca hη]

/-- `a_h 𝔡₂ ≤ 𝔏₂⁻⁵`. -/
theorem retainedCal_precision_mul_d2_le (p : ReferenceSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    p.precision h * p.common.d2 ≤ 1 / p.common.L2 ^ 5 := by
  have := p.retainedCal_eta_mul_barH_mul_d2_le hhi
  unfold precision
  have hca := c.ca_pos
  have hca1 : c.ca ≤ 1 := by linarith [c.ca_lt_tenth]
  have hpos : 0 ≤ p.eta * p.barH h * p.common.d2 :=
    by have := p.eta_pos; have := p.barH_pos h; have := p.common.d2_pos; positivity
  calc c.ca * p.eta * p.barH h * p.common.d2 = c.ca * (p.eta * p.barH h * p.common.d2) := by ring
    _ ≤ 1 * (p.eta * p.barH h * p.common.d2) := mul_le_mul_of_nonneg_right hca1 hpos
    _ ≤ _ := by linarith

theorem retainedCal_precision_le_one (p : ReferenceSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    p.precision h ≤ 1 := by
  have h1 := p.retainedCal_precision_mul_d2_le hhi
  have hd := p.common.one_lt_d2
  have hL5 : 1 ≤ p.common.L2 ^ 5 := one_le_pow₀ p.common.one_lt_L2.le
  have hp := p.precision_pos h
  have h2 : 1 / p.common.L2 ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hL5
  nlinarith

/-- `𝔡₂ (h E_h)² ≤ 𝔏₂⁻¹³`. -/
theorem retainedCal_d2_mul_hE_sq_le (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 ≤ h)
    (hhi : h ≤ p.hC) : p.common.d2 * (h * p.retainedCalE h) ^ 2 ≤ 1 / p.common.L2 ^ 13 := by
  have hbh : h ≤ p.barH h := le_max_left _ _
  have hE := p.retainedCal_E_sq h
  have e := p.retainedCal_barH_mul_tolerance h
  have hL := p.common.L2_pos
  have hca := c.ca_pos
  have hca1 : c.ca ≤ 1 := by linarith [c.ca_lt_tenth]
  have hη := p.eta_pos
  have hb := p.barH_pos h
  have ht := p.tolerance_pos h
  -- (hE)² = ca η h² tol/L2² ≤ ca η h tol h/ ... use h² tol ≤ h tol barH = h/L2^4
  have h1 : h ^ 2 * p.tolerance h ≤ h / p.common.L2 ^ 4 := by
    have : h * (p.tolerance h * h) ≤ h * (p.tolerance h * p.barH h) := by
      apply mul_le_mul_of_nonneg_left _ hh
      exact mul_le_mul_of_nonneg_left hbh ht.le
    have e' : p.tolerance h * p.barH h = 1 / p.common.L2 ^ 4 := by rw [mul_comm]; exact e
    rw [e'] at this
    calc h ^ 2 * p.tolerance h = h * (p.tolerance h * h) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h2 : (h * p.retainedCalE h) ^ 2 ≤ c.ca * p.eta * (h / p.common.L2 ^ 4) / p.common.L2 ^ 2 := by
    rw [mul_pow, hE]
    have : h ^ 2 * (c.ca * p.eta * p.tolerance h / p.common.L2 ^ 2) =
        c.ca * p.eta * (h ^ 2 * p.tolerance h) / p.common.L2 ^ 2 := by ring
    rw [this]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 := p.retainedCal_eta_mul_h_mul_d2_le hhi
  calc p.common.d2 * (h * p.retainedCalE h) ^ 2
      ≤ p.common.d2 * (c.ca * p.eta * (h / p.common.L2 ^ 4) / p.common.L2 ^ 2) :=
        mul_le_mul_of_nonneg_left h2 p.common.d2_pos.le
    _ = c.ca * (p.eta * h * p.common.d2) / p.common.L2 ^ 6 := by field_simp
    _ ≤ 1 * (1 / p.common.L2 ^ 7) / p.common.L2 ^ 6 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : 0 ≤ p.eta * h * p.common.d2 := by
          have := p.common.d2_pos; positivity
        calc c.ca * (p.eta * h * p.common.d2) ≤ 1 * (p.eta * h * p.common.d2) :=
              mul_le_mul_of_nonneg_right hca1 this
          _ ≤ 1 * (1 / p.common.L2 ^ 7) := by linarith
    _ = 1 / p.common.L2 ^ 13 := by field_simp

/-- `a_h 𝔏₁ 𝔡₂ ≤ 𝔏₁/𝔏₂⁵` (the hypothesis `a p 𝔡₂ ≤ c` of Lemma `lem:matched-mean`, `p = 𝔏₁`). -/
theorem retainedCal_precision_mul_L1_mul_d2_le (p : ReferenceSchedule c data) {h : ℝ}
    (hhi : h ≤ p.hC) :
    p.precision h * p.common.L1 * p.common.d2 ≤ p.common.L1 / p.common.L2 ^ 5 := by
  have h1 := p.retainedCal_precision_mul_d2_le hhi
  have hL1 := p.common.L1_pos
  calc p.precision h * p.common.L1 * p.common.d2 = p.common.L1 * (p.precision h * p.common.d2) := by ring
    _ ≤ p.common.L1 * (1 / p.common.L2 ^ 5) := mul_le_mul_of_nonneg_left h1 hL1.le
    _ = _ := by ring

/-- `a_h 𝔏₁² 𝔡₂ ≤ 𝔏₁²/𝔏₂⁵` (the hypothesis `a p² 𝔡₂ ≪ 1` of Lemmas `lem:covariance-test`,
`lem:mixed-time`). -/
theorem retainedCal_precision_mul_L1_sq_mul_d2_le (p : ReferenceSchedule c data) {h : ℝ}
    (hhi : h ≤ p.hC) :
    p.precision h * p.common.L1 ^ 2 * p.common.d2 ≤ p.common.L1 ^ 2 / p.common.L2 ^ 5 := by
  have h1 := p.retainedCal_precision_mul_d2_le hhi
  have hL1 := p.common.L1_pos
  calc p.precision h * p.common.L1 ^ 2 * p.common.d2 = p.common.L1 ^ 2 * (p.precision h * p.common.d2) := by ring
    _ ≤ p.common.L1 ^ 2 * (1 / p.common.L2 ^ 5) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- `(h E_h)² L_h/𝔏₂ ≤ 𝔏₂⁻¹²`. -/
theorem retainedCal_hE_sq_mul_tolerance_le (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h) :
    (h * p.retainedCalE h) ^ 2 * (p.tolerance h / p.common.L2) ≤ 1 / p.common.L2 ^ 12 := by
  have hL := p.common.L2_pos
  have hht := p.step_mul_tolerance_le hh
  have hη := p.retainedCal_eta_le_inv_L2
  have hca := c.ca_pos
  have hca1 : c.ca ≤ 1 := by linarith [c.ca_lt_tenth]
  have hE := p.retainedCal_E_sq h
  have hp := p.eta_pos
  have hpos : 0 ≤ h * p.tolerance h := mul_nonneg hh.le (p.tolerance_pos h).le
  have h8 : (h * p.tolerance h) ^ 2 ≤ 1 / p.common.L2 ^ 8 := by
    have := pow_le_pow_left₀ hpos hht 2
    calc (h * p.tolerance h) ^ 2 ≤ (1 / p.common.L2 ^ 4) ^ 2 := this
      _ = 1 / p.common.L2 ^ 8 := by rw [div_pow, ← pow_mul]; norm_num
  have e : (h * p.retainedCalE h) ^ 2 * (p.tolerance h / p.common.L2) =
      c.ca * p.eta * (h * p.tolerance h) ^ 2 / p.common.L2 ^ 3 := by
    rw [mul_pow, hE]; field_simp
  rw [e]
  have h3 : c.ca * p.eta * (h * p.tolerance h) ^ 2 ≤ 1 * (1 / p.common.L2) * (1 / p.common.L2 ^ 8) := by
    apply mul_le_mul _ h8 (sq_nonneg _) (by positivity)
    exact mul_le_mul hca1 hη hp.le (by norm_num)
  calc c.ca * p.eta * (h * p.tolerance h) ^ 2 / p.common.L2 ^ 3
      ≤ 1 * (1 / p.common.L2) * (1 / p.common.L2 ^ 8) / p.common.L2 ^ 3 :=
        div_le_div_of_nonneg_right h3 (by positivity)
    _ = 1 / p.common.L2 ^ 12 := by field_simp

/-- `h E_h √(L_h/𝔏₂) ≤ 𝔏₂⁻⁶` (manuscript: `≤ 𝔏₂⁻⁵`, the margin of `eq:kl-shift`). -/
theorem retainedCal_hE_sqrt_tolerance_le (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h) :
    h * p.retainedCalE h * Real.sqrt (p.tolerance h / p.common.L2) ≤ 1 / p.common.L2 ^ 6 := by
  have hL := p.common.L2_pos
  have ht := p.tolerance_pos h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ 1 / p.common.L2 ^ 12 := p.retainedCal_hE_sq_mul_tolerance_le hh
    _ = (1 / p.common.L2 ^ 6) ^ 2 := by rw [div_pow, ← pow_mul]; norm_num

/-- `h² E_h √𝔡₂ ≤ 𝔏₂⁻⁶` (the margin of Lemma `lem:computed-neighborhood`). -/
theorem retainedCal_h_sq_E_sqrt_d2_le (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h)
    (hhi : h ≤ p.hC) :
    h ^ 2 * p.retainedCalE h * Real.sqrt p.common.d2 ≤ 1 / p.common.L2 ^ 6 := by
  have hL := p.common.L2_pos
  have hd := p.common.d2_pos
  have h1 := p.retainedCal_d2_mul_hE_sq_le hh.le hhi
  have hh1 : h ≤ 1 := hhi.trans p.retainedCal_hC_le_one
  have hL1 : 1 / p.common.L2 ^ 13 ≤ 1 / p.common.L2 ^ 12 :=
    one_div_le_one_div_of_le (pow_pos hL 12)
      (pow_le_pow_right₀ p.common.one_lt_L2.le (by decide))
  apply le_of_sq_le_sq _ (by positivity)
  have e : (h ^ 2 * p.retainedCalE h * Real.sqrt p.common.d2) ^ 2 =
      h ^ 2 * (p.common.d2 * (h * p.retainedCalE h) ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]; ring
  rw [e]
  have h2 : h ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 ≤ p.common.d2 * (h * p.retainedCalE h) ^ 2 := by positivity
  calc h ^ 2 * (p.common.d2 * (h * p.retainedCalE h) ^ 2)
      ≤ 1 * (p.common.d2 * (h * p.retainedCalE h) ^ 2) := mul_le_mul_of_nonneg_right h2 hpos
    _ ≤ 1 / p.common.L2 ^ 12 := by linarith
    _ = (1 / p.common.L2 ^ 6) ^ 2 := by rw [div_pow, ← pow_mul]; norm_num

/-! ### Fine intervals (`h ≤ h_f`): `h̄ = h_f`, `L_h = 𝔡₂`, `ε_h² = η 𝔡₂` -/

theorem retainedCal_fine_barH (p : ReferenceSchedule c data) {h : ℝ} (hf : h ≤ p.hF) :
    p.barH h = p.hF := max_eq_right hf

theorem retainedCal_fine_epsilon_sq (p : ReferenceSchedule c data) {h : ℝ} (hf : h ≤ p.hF) :
    p.epsilon h ^ 2 = p.eta * p.common.d2 := by
  rw [p.epsilon_sq h, p.fine_tolerance hf]

theorem retainedCal_fine_E_sq (p : ReferenceSchedule c data) {h : ℝ} (hf : h ≤ p.hF) :
    p.retainedCalE h ^ 2 = c.ca * p.eta * p.common.d2 / p.common.L2 ^ 2 := by
  rw [p.retainedCal_E_sq h, p.fine_tolerance hf]

/-- `√a_h 𝔡₂ = E_h/𝔏₂` on fine intervals. -/
theorem retainedCal_fine_sqrt_precision_mul_d2 (p : ReferenceSchedule c data) {h : ℝ}
    (hf : h ≤ p.hF) :
    Real.sqrt (p.precision h) * p.common.d2 = p.retainedCalE h / p.common.L2 := by
  rw [← p.fine_tolerance hf]
  exact p.retainedCal_sqrt_precision_mul_tolerance h

/-- `h_f² 𝔡₂^{3/2} √𝔡₁ ≤ 𝔏₂⁻⁸`, written as `h_f² (𝔡₂ √𝔡₂) √𝔡₁`. -/
theorem retainedCal_fine_hF_sq_d2_pow_le (p : ReferenceSchedule c data) :
    p.hF ^ 2 * (p.common.d2 * Real.sqrt p.common.d2) * Real.sqrt p.common.d1 ≤
      1 / p.common.L2 ^ 8 := by
  have hL := p.common.L2_pos
  have hd1 := p.common.d1_pos
  have hd2 := p.common.d2_pos
  have hF := p.retainedCal_hF_mul_d2
  have h2 : p.common.d2 = p.common.L2 * p.common.d1 := rfl
  apply le_of_sq_le_sq _ (by positivity)
  have e : (p.hF ^ 2 * (p.common.d2 * Real.sqrt p.common.d2) * Real.sqrt p.common.d1) ^ 2 =
      (p.hF * p.common.d2) ^ 4 * (p.common.d1 / p.common.d2) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le]
    field_simp
  rw [e, hF, h2]
  have : p.common.d1 / (p.common.L2 * p.common.d1) = 1 / p.common.L2 := by field_simp
  rw [this]
  have hL1 : 1 ≤ p.common.L2 := p.common.one_lt_L2.le
  calc (1 / p.common.L2 ^ 4) ^ 4 * (1 / p.common.L2) ≤ (1 / p.common.L2 ^ 4) ^ 4 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_one hL).2 hL1
    _ = (1 / p.common.L2 ^ 8) ^ 2 := by rw [div_pow, div_pow, ← pow_mul, ← pow_mul]; norm_num

/-- `h_f E_h √𝔡₂ ≤ √η/𝔏₂⁵` on fine intervals. -/
theorem retainedCal_fine_hF_E_sqrt_d2_le (p : ReferenceSchedule c data) {h : ℝ} (hf : h ≤ p.hF) :
    p.hF * p.retainedCalE h * Real.sqrt p.common.d2 ≤ Real.sqrt p.eta / p.common.L2 ^ 5 := by
  have hL := p.common.L2_pos
  have hd2 := p.common.d2_pos
  have hη := p.eta_pos
  have hca := c.ca_pos
  have hca1 : c.ca ≤ 1 := by linarith [c.ca_lt_tenth]
  apply le_of_sq_le_sq _ (by positivity)
  have hE := p.retainedCal_fine_E_sq hf
  have hF := p.retainedCal_hF_mul_d2
  rw [div_pow, Real.sq_sqrt hη.le, mul_pow, mul_pow, Real.sq_sqrt hd2.le, hE]
  have e : p.hF ^ 2 * (c.ca * p.eta * p.common.d2 / p.common.L2 ^ 2) * p.common.d2 =
      c.ca * p.eta * (p.hF * p.common.d2) ^ 2 / p.common.L2 ^ 2 := by ring
  rw [e, hF]
  have : c.ca * p.eta * (1 / p.common.L2 ^ 4) ^ 2 / p.common.L2 ^ 2 =
      c.ca * (p.eta / (p.common.L2 ^ 5) ^ 2) := by field_simp
  rw [this]
  calc c.ca * (p.eta / (p.common.L2 ^ 5) ^ 2) ≤ 1 * (p.eta / (p.common.L2 ^ 5) ^ 2) :=
        mul_le_mul_of_nonneg_right hca1 (by positivity)
    _ = _ := one_mul _

/-! ### The clipping radius -/

theorem retainedCal_eta_mul_h_mul_L1_mul_d2_le (p : ReferenceSchedule c data) {h : ℝ}
    (hhi : h ≤ p.hC) :
    p.eta * h * p.common.L1 * p.common.d2 ≤ p.common.L1 / p.common.L2 ^ 7 := by
  have h1 := p.retainedCal_eta_mul_h_mul_d2_le hhi
  have hL1 := p.common.L1_pos
  calc p.eta * h * p.common.L1 * p.common.d2 = p.common.L1 * (p.eta * h * p.common.d2) := by ring
    _ ≤ p.common.L1 * (1 / p.common.L2 ^ 7) := mul_le_mul_of_nonneg_left h1 hL1.le
    _ = _ := by ring

/-- `R_h² h/η ≤ 2 C_clip² (𝔏₂⁻⁴ + 𝔏₁ 𝔏₂⁻⁸)` (Appendix `app:parameters`, "Reverse SDE step"):
the stochastic part of the remaining drift contributes `𝔏₁ (h L_h)² ≤ 𝔏₁ 𝔏₂⁻⁸`, the residual
tolerance `ε_h² h/η = h L_h ≤ 𝔏₂⁻⁴`. -/
theorem retainedCal_clipRadius_sq_mul_le (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h) :
    p.clipRadius h ^ 2 * h / p.eta ≤
      2 * c.Cclip ^ 2 * (1 / p.common.L2 ^ 4 + p.common.L1 / p.common.L2 ^ 8) := by
  have hL := p.common.L2_pos
  have hL1 := p.common.L1_pos
  have hη := p.eta_pos
  have ht := p.tolerance_pos h
  have hht := p.step_mul_tolerance_le hh
  have hpos : 0 ≤ h * p.tolerance h := mul_nonneg hh.le ht.le
  set s := Real.sqrt (p.eta * h * p.common.L1) with hs
  have hs2 : s ^ 2 = p.eta * h * p.common.L1 := Real.sq_sqrt (by positivity)
  have hε := p.epsilon_sq h
  have h8 : (h * p.tolerance h) ^ 2 ≤ 1 / p.common.L2 ^ 8 := by
    have := pow_le_pow_left₀ hpos hht 2
    calc (h * p.tolerance h) ^ 2 ≤ (1 / p.common.L2 ^ 4) ^ 2 := this
      _ = 1 / p.common.L2 ^ 8 := by rw [div_pow, ← pow_mul]; norm_num
  have hR : p.clipRadius h = c.Cclip * (p.epsilon h + s * p.tolerance h) := rfl
  rw [hR, div_le_iff₀ hη]
  have hsq : (p.epsilon h + s * p.tolerance h) ^ 2 ≤
      2 * p.epsilon h ^ 2 + 2 * (s * p.tolerance h) ^ 2 := by
    nlinarith [sq_nonneg (p.epsilon h - s * p.tolerance h)]
  have hCc : 0 ≤ c.Cclip ^ 2 := sq_nonneg _
  have e1 : p.epsilon h ^ 2 * h = p.eta * (h * p.tolerance h) := by rw [hε]; ring
  have e2 : (s * p.tolerance h) ^ 2 * h = p.eta * (p.common.L1 * (h * p.tolerance h) ^ 2) := by
    rw [mul_pow, hs2]; ring
  have key : (p.epsilon h + s * p.tolerance h) ^ 2 * h ≤
      p.eta * (2 * (1 / p.common.L2 ^ 4 + p.common.L1 / p.common.L2 ^ 8)) := by
    calc (p.epsilon h + s * p.tolerance h) ^ 2 * h
        ≤ (2 * p.epsilon h ^ 2 + 2 * (s * p.tolerance h) ^ 2) * h :=
          mul_le_mul_of_nonneg_right hsq hh.le
      _ = 2 * (p.epsilon h ^ 2 * h) + 2 * ((s * p.tolerance h) ^ 2 * h) := by ring
      _ = 2 * (p.eta * (h * p.tolerance h)) +
          2 * (p.eta * (p.common.L1 * (h * p.tolerance h) ^ 2)) := by rw [e1, e2]
      _ ≤ 2 * (p.eta * (1 / p.common.L2 ^ 4)) +
          2 * (p.eta * (p.common.L1 * (1 / p.common.L2 ^ 8))) := by
        have a1 := mul_le_mul_of_nonneg_left hht hη.le
        have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hL1.le) hη.le
        linarith
      _ = _ := by ring
  calc (c.Cclip * (p.epsilon h + s * p.tolerance h)) ^ 2 * h
      = c.Cclip ^ 2 * ((p.epsilon h + s * p.tolerance h) ^ 2 * h) := by ring
    _ ≤ c.Cclip ^ 2 * (p.eta * (2 * (1 / p.common.L2 ^ 4 + p.common.L1 / p.common.L2 ^ 8))) :=
        mul_le_mul_of_nonneg_left key hCc
    _ = _ := by ring

end ReferenceSchedule
end SqrtDiffusion.Parameters
