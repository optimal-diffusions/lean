import SqrtDiffusion.Parameters.RetainedCalibration

/-! # Node counts, validation grid, estimate errors and startup for the retained schedule

Manuscript Appendix `app:parameters`, paragraph "Counts and allowances", with
`J = K_Pic = J_cov = ⌈C₀ 𝔏₁⌉` (`Common.J`), `J_val = ⌈C₀ 𝔏₁²⌉` (`Common.retainedCalJval`),
`τ₀ = h 2^{-J}` (`ReferenceSchedule.startup`).

Consumers (statement labels of `main_upper_v2.tex`):

* `retainedCal_validation_node_margin_mid`, `retainedCal_validation_node_margin`:
  `eq:validation-node-margin` and the first condition of `eq:val-grid`
  (`lem:residual-validation`; used in the proof of `lem:coarse-residual`, line 5403).
* `retainedCal_estimate_margin`: the second condition of `eq:val-grid`,
  `ε_est = C E_h ≤ ε_h/(C log J_val)` (`lem:residual-validation`, `lem:coarse-residual`,
  `prop:predictor-certificate`(iii) through `eq:completeness-hypotheses`).
* `retainedCal_wide_residual_margin`, `retainedCal_startup_margin`: the displayed bound of
  "Counts and allowances", `(𝔡₂𝔏₂)^C(ρ_*^{1-J} + 4^{-K_Pic} + τ₀/h) ≤ ε_h/(C log J_val) ≤ ε_h`
  (`prop:approximate-exact-counterpart` with `eq:wide-residual-estimate`,
  `prop:predictor-certificate`(iii) `eq:completeness-hypotheses`), and the startup hypothesis (c) of
  `lem:residual-validation` (`τ₀ 𝔡₂^{3/2} ≪ ε_h/log J_val`, `lem:coarse-residual`).

`Ω_h` is the manuscript's definition (line 4494) with explicit exponent `C_Ω`.
All hypotheses are `0 < h ≤ h_c` (every interval of the grid) and the calibration.
-/
noncomputable section
namespace SqrtDiffusion.Parameters

namespace ReferenceSchedule
variable {c : Constants} {data : ProblemData}

/-- `Ω_h`, the bound on the derivative of the Picard correction (manuscript line 4494, with the
exponent `C_Ω = COmega`): on coarse intervals `𝔏₁^{C_Ω}(√(L_h/𝔏₂) + h√𝔡₂ + E_h)`, on fine intervals
`𝔏₁^{C_Ω}(h_f 𝔡₂^{3/2} + E_h)`. -/
def retainedCalOmega (p : ReferenceSchedule c data) (COmega : ℕ) (h : ℝ) : ℝ :=
  if p.hF < h then
    p.common.L1 ^ COmega *
      (Real.sqrt (p.tolerance h / p.common.L2) + h * Real.sqrt p.common.d2 + p.retainedCalE h)
  else
    p.common.L1 ^ COmega *
      (p.hF * (p.common.d2 * Real.sqrt p.common.d2) + p.retainedCalE h)

theorem retainedCal_epsilon_le_sqrt_d2_div_L2 (p : ReferenceSchedule c data) (h : ℝ) :
    p.epsilon h ≤ Real.sqrt (p.common.d2 / p.common.L2) := by
  apply Real.le_sqrt_of_sq_le
  have h1 := p.retainedCal_epsilon_sq_le_d2 h
  have h2 := p.retainedCal_eta_le_inv_L2
  have hd := p.common.d2_pos
  calc p.epsilon h ^ 2 ≤ p.eta * p.common.d2 := h1
    _ ≤ 1 / p.common.L2 * p.common.d2 := mul_le_mul_of_nonneg_right h2 hd.le
    _ = p.common.d2 / p.common.L2 := by ring

theorem retainedCal_E_le_sqrt_d2_div_L2 (p : ReferenceSchedule c data) (h : ℝ) :
    p.retainedCalE h ≤ Real.sqrt (p.common.d2 / p.common.L2) := by
  have h1 := p.retainedCal_E_le h
  have h2 := p.retainedCal_epsilon_le_sqrt_d2_div_L2 h
  have hL := p.common.one_lt_L2
  have hε := (p.epsilon_pos h).le
  have : p.epsilon h / p.common.L2 ≤ p.epsilon h := by
    rw [div_le_iff₀ p.common.L2_pos]; nlinarith
  linarith

/-- `Ω_h ≤ 3 𝔏₁^{C_Ω} √(𝔡₂/𝔏₂)` on every interval. -/
theorem retainedCal_Omega_le (p : ReferenceSchedule c data) (COmega : ℕ) {h : ℝ} (hh : 0 < h)
    (hhi : h ≤ p.hC) :
    p.retainedCalOmega COmega h ≤
      3 * p.common.L1 ^ COmega * Real.sqrt (p.common.d2 / p.common.L2) := by
  have hL := p.common.one_lt_L2
  have hd := p.common.d2_pos
  have hT0 : 0 ≤ Real.sqrt (p.common.d2 / p.common.L2) := Real.sqrt_nonneg _
  have hE := p.retainedCal_E_le_sqrt_d2_div_L2 h
  have hL1pow : 0 ≤ p.common.L1 ^ COmega := (pow_pos p.common.L1_pos _).le
  unfold retainedCalOmega
  split_ifs with hf
  · have h1 : Real.sqrt (p.tolerance h / p.common.L2) ≤ Real.sqrt (p.common.d2 / p.common.L2) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (p.retainedCal_tolerance_le_d2 h) p.common.L2_pos.le)
    have hh1 : h ≤ 1 := hhi.trans p.retainedCal_hC_le_one
    have hhL : h ≤ 1 / p.common.L2 := by
      refine hhi.trans ?_
      refine p.retainedCal_hC_le_inv_L2_pow.trans ?_
      exact one_div_le_one_div_of_le p.common.L2_pos (by
        calc p.common.L2 = p.common.L2 ^ 1 := (pow_one _).symm
          _ ≤ p.common.L2 ^ 7 := pow_le_pow_right₀ hL.le (by decide))
    have h2 : h * Real.sqrt p.common.d2 ≤ Real.sqrt (p.common.d2 / p.common.L2) := by
      apply le_of_sq_le_sq _ hT0
      rw [mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt (by positivity)]
      have : h ^ 2 ≤ 1 / p.common.L2 := by nlinarith
      calc h ^ 2 * p.common.d2 ≤ 1 / p.common.L2 * p.common.d2 :=
            mul_le_mul_of_nonneg_right this hd.le
        _ = _ := by ring
    calc p.common.L1 ^ COmega * (Real.sqrt (p.tolerance h / p.common.L2) + h * Real.sqrt p.common.d2
          + p.retainedCalE h)
        ≤ p.common.L1 ^ COmega * (3 * Real.sqrt (p.common.d2 / p.common.L2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hL1pow
      _ = _ := by ring
  · have h2 : p.hF * (p.common.d2 * Real.sqrt p.common.d2) ≤ Real.sqrt (p.common.d2 / p.common.L2) := by
      apply le_of_sq_le_sq _ hT0
      have e : (p.hF * (p.common.d2 * Real.sqrt p.common.d2)) ^ 2 =
          (p.hF * p.common.d2) ^ 2 * p.common.d2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]; ring
      rw [e, Real.sq_sqrt (by positivity), p.retainedCal_hF_mul_d2]
      have : (1 / p.common.L2 ^ 4) ^ 2 ≤ 1 / p.common.L2 := by
        rw [div_pow, ← pow_mul, one_pow]
        apply one_div_le_one_div_of_le p.common.L2_pos
        calc p.common.L2 = p.common.L2 ^ 1 := (pow_one _).symm
          _ ≤ p.common.L2 ^ (4 * 2) := pow_le_pow_right₀ hL.le (by decide)
      calc (1 / p.common.L2 ^ 4) ^ 2 * p.common.d2 ≤ 1 / p.common.L2 * p.common.d2 :=
            mul_le_mul_of_nonneg_right this hd.le
        _ = _ := by ring
    calc p.common.L1 ^ COmega * (p.hF * (p.common.d2 * Real.sqrt p.common.d2) + p.retainedCalE h)
        ≤ p.common.L1 ^ COmega * (3 * Real.sqrt (p.common.d2 / p.common.L2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hL1pow
      _ = _ := by ring

/-- The crude polynomial bound `Ω_h ≤ 3 𝔏₁^{C_Ω} 𝔡₂` ("`Ω_h` is bounded by a fixed polynomial in
`𝔡₂` and `𝔏₂`"). -/
theorem retainedCal_Omega_le_poly (p : ReferenceSchedule c data) (COmega : ℕ) {h : ℝ} (hh : 0 < h)
    (hhi : h ≤ p.hC) : p.retainedCalOmega COmega h ≤ 3 * p.common.L1 ^ COmega * p.common.d2 := by
  refine (p.retainedCal_Omega_le COmega hh hhi).trans ?_
  have hd := p.common.one_lt_d2
  have hL := p.common.one_lt_L2
  have h1 : Real.sqrt (p.common.d2 / p.common.L2) ≤ p.common.d2 := by
    apply Real.sqrt_le_iff.2
    refine ⟨by linarith, ?_⟩
    rw [div_le_iff₀ p.common.L2_pos]
    nlinarith
  have := (pow_pos p.common.L1_pos COmega).le
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem retainedCal_Omega_nonneg (p : ReferenceSchedule c data) (COmega : ℕ) (h : ℝ) :
    0 ≤ p.retainedCalOmega COmega h := by
  have hE := p.retainedCal_E_nonneg h
  have hL1 := (pow_pos p.common.L1_pos COmega).le
  have hd := p.common.d2_pos
  unfold retainedCalOmega
  split_ifs with hf
  · have hh : 0 < h := lt_trans p.hF_pos hf
    have := p.tolerance_pos h
    positivity
  · have := p.hF_pos
    positivity

/-! ### The validation grid (`eq:validation-node-margin`, `eq:val-grid`) -/

/-- **`eq:validation-node-margin`, middle inequality**: with `V = Ω_h`, `ε = ε_h`,
`C = C_grid` and `J = ⌈C₀𝔏₁⌉`,
`C_grid log(2 + C_grid J Ω_h/ε_h) ≤ 𝔏₁/2`.  The proof is the manuscript's: reciprocals of tolerances
and `Ω_h` are polynomial in `𝔡₂, 𝔏₂`, so the logarithm is at most `𝔏₀ + O(log 𝔏₁)`, and
`C_{𝔏₁}` is large (`RetainedCalibration`, items `4 C_grid`, `8 C_grid A`, `(16 C_grid B)²`). -/
theorem retainedCal_validation_node_margin_mid (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    A.Cgrid * Real.log (2 + A.Cgrid * (p.common.J : ℝ) * p.retainedCalOmega A.COmega h /
        p.epsilon h) ≤ p.common.L1 / 2 := by
  have hL1 := p.common.one_lt_L1
  have hL2 := p.common.one_lt_L2
  have hd := p.common.one_lt_d2
  have hCg := A.Cgrid_pos
  have hC0 := p.common.constants.one_le_C0
  have hεp := p.epsilon_pos h
  have hεl := p.retainedCal_inv_sq_le_epsilon hhi
  have hΩ := p.retainedCal_Omega_le_poly A.COmega hh hhi
  have hΩ0 := p.retainedCal_Omega_nonneg A.COmega h
  have hJ := p.common.retainedCal_J_le
  have hJ0 : (0 : ℝ) ≤ p.common.J := Nat.cast_nonneg _
  set M : ℝ := p.common.L1 ^ (A.COmega + 1) * p.common.d2 * p.common.L2 ^ 2 with hMdef
  have hL1pow : 1 ≤ p.common.L1 ^ (A.COmega + 1) := one_le_pow₀ hL1.le
  have hL2pow : 1 ≤ p.common.L2 ^ 2 := one_le_pow₀ hL2.le
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    have : 1 ≤ p.common.L1 ^ (A.COmega + 1) * p.common.d2 := by nlinarith
    nlinarith
  have hMpos : 0 < M := by linarith
  -- the inner term
  have hinner : A.Cgrid * (p.common.J : ℝ) * p.retainedCalOmega A.COmega h / p.epsilon h ≤
      6 * A.Cgrid * p.common.constants.C0 * M := by
    rw [div_le_iff₀ hεp]
    have hMε : p.common.L1 ^ (A.COmega + 1) * p.common.d2 ≤ M * p.epsilon h := by
      have : M * (1 / p.common.L2 ^ 2) ≤ M * p.epsilon h := mul_le_mul_of_nonneg_left hεl hMpos.le
      calc p.common.L1 ^ (A.COmega + 1) * p.common.d2 = M * (1 / p.common.L2 ^ 2) := by
            rw [hMdef]; field_simp
        _ ≤ _ := this
    have h1 : (p.common.J : ℝ) * p.retainedCalOmega A.COmega h ≤
        (2 * (p.common.constants.C0 * p.common.L1)) *
          (3 * p.common.L1 ^ A.COmega * p.common.d2) :=
      mul_le_mul hJ hΩ hΩ0 (by positivity)
    calc A.Cgrid * (p.common.J : ℝ) * p.retainedCalOmega A.COmega h
        = A.Cgrid * ((p.common.J : ℝ) * p.retainedCalOmega A.COmega h) := by ring
      _ ≤ A.Cgrid * ((2 * (p.common.constants.C0 * p.common.L1)) *
          (3 * p.common.L1 ^ A.COmega * p.common.d2)) := mul_le_mul_of_nonneg_left h1 hCg.le
      _ = 6 * A.Cgrid * p.common.constants.C0 *
          (p.common.L1 ^ (A.COmega + 1) * p.common.d2) := by ring
      _ ≤ 6 * A.Cgrid * p.common.constants.C0 * (M * p.epsilon h) :=
          mul_le_mul_of_nonneg_left hMε (by positivity)
      _ = 6 * A.Cgrid * p.common.constants.C0 * M * p.epsilon h := by ring
  have hbound : 2 + A.Cgrid * (p.common.J : ℝ) * p.retainedCalOmega A.COmega h / p.epsilon h ≤
      (2 + 6 * A.Cgrid * p.common.constants.C0) * M := by nlinarith
  have hpos : 0 < 2 + A.Cgrid * (p.common.J : ℝ) * p.retainedCalOmega A.COmega h / p.epsilon h := by
    have : 0 ≤ A.Cgrid * (p.common.J : ℝ) * p.retainedCalOmega A.COmega h / p.epsilon h := by
      positivity
    linarith
  have hlog := Real.log_le_log hpos hbound
  have hQ : 0 < 2 + 6 * A.Cgrid * p.common.constants.C0 := by positivity
  have hlogM : Real.log M = ((A.COmega : ℝ) + 1) * Real.log p.common.L1 + Real.log p.common.d2 +
      2 * Real.log p.common.L2 := by
    rw [hMdef, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [Real.log_mul hQ.ne' hMpos.ne', hlogM] at hlog
  have hd2 := p.common.retainedCal_log_d2_le
  have hL2e := p.common.retainedCal_log_L2
  have hL0 := p.common.retainedCal_L0_eq
  have hlogL1 := p.common.retainedCal_log_L1_nonneg
  have hB0 : 0 ≤ retainedNodeB c A := by
    unfold retainedNodeB
    positivity
  -- the budget
  obtain ⟨_, _, _, h4, h5, h6, -⟩ := hc
  have hL1ge : p.common.constants.CL1 ≤ p.common.L1 := p.common.retainedCal_CL1_le_L1
  have hCL1pos : 0 < p.common.constants.CL1 := by linarith [p.common.constants.one_le_CL1]
  have hbud := retainedCal_log_budget (A := retainedNodeA c A) (B := retainedNodeB c A)
    (θ := 1 / (4 * A.Cgrid)) (x := p.common.L1) hB0 (by positivity) hL1.le
    (by
      have : 2 * retainedNodeA c A / (1 / (4 * A.Cgrid)) = 8 * A.Cgrid * retainedNodeA c A := by
        field_simp; ring
      rw [this]; exact h5.trans hL1ge)
    (by
      have : 4 * retainedNodeB c A / (1 / (4 * A.Cgrid)) = 16 * A.Cgrid * retainedNodeB c A := by
        field_simp; ring
      rw [this]; exact h6.trans hL1ge)
  have hΛ : Real.log (2 + A.Cgrid * (p.common.J : ℝ) * p.retainedCalOmega A.COmega h /
      p.epsilon h) ≤ retainedNodeA c A + p.common.L0 +
        retainedNodeB c A * Real.log p.common.L1 := by
    unfold retainedNodeA retainedNodeB
    rw [hL2e] at hlog
    have hlog2 : Real.log (2 + A.Cgrid * (p.common.J : ℝ) * p.retainedCalOmega A.COmega h /
        p.epsilon h) ≤ Real.log (2 + 6 * A.Cgrid * c.C0) +
        (((A.COmega : ℝ) + 1) * Real.log p.common.L1 + Real.log p.common.d2 +
          2 * ((c.CL2 : ℝ) * Real.log p.common.L1)) := hlog
    have hd2' : Real.log p.common.d2 ≤ p.common.L0 + 1 + ((c.CL2 : ℝ) + 1) * Real.log p.common.L1 := hd2
    nlinarith
  have hL0b : A.Cgrid * p.common.L0 ≤ p.common.L1 / 4 := by
    rw [hL0]
    rw [mul_div_assoc', div_le_iff₀ hCL1pos]
    have h4' : 4 * A.Cgrid ≤ p.common.constants.CL1 := h4
    have := mul_le_mul_of_nonneg_left h4' p.common.L1_pos.le
    nlinarith
  have hbud' : A.Cgrid * (retainedNodeA c A + retainedNodeB c A * Real.log p.common.L1) ≤
      p.common.L1 / 4 := by
    have := mul_le_mul_of_nonneg_left hbud hCg.le
    calc _ ≤ A.Cgrid * (1 / (4 * A.Cgrid) * p.common.L1) := this
      _ = p.common.L1 / 4 := by field_simp
  calc A.Cgrid * Real.log (2 + A.Cgrid * (p.common.J : ℝ) * p.retainedCalOmega A.COmega h /
        p.epsilon h)
      ≤ A.Cgrid * (retainedNodeA c A + p.common.L0 + retainedNodeB c A * Real.log p.common.L1) :=
        mul_le_mul_of_nonneg_left hΛ hCg.le
    _ = A.Cgrid * (retainedNodeA c A + retainedNodeB c A * Real.log p.common.L1) +
        A.Cgrid * p.common.L0 := by ring
    _ ≤ p.common.L1 / 2 := by linarith

/-- **The first condition of `eq:val-grid`** with `V = Ω_h`, `ε = ε_h` and the constant `C = C_grid`
(`C_grid ≥ 48/c_ρ` of `Predictor/ResidualValidation.lean`):
`C_grid J log(2 + C_grid J Ω_h/ε_h) ≤ J_val`, for `J = ⌈C₀𝔏₁⌉` and `J_val = ⌈C₀𝔏₁²⌉`. -/
theorem retainedCal_validation_node_margin (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    A.Cgrid * (p.common.J : ℝ) * Real.log (2 + A.Cgrid * (p.common.J : ℝ) *
        p.retainedCalOmega A.COmega h / p.epsilon h) ≤ p.common.retainedCalJval := by
  have hmid := p.retainedCal_validation_node_margin_mid A hc hh hhi
  have hJ0 : (0 : ℝ) ≤ p.common.J := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hmid hJ0
  calc A.Cgrid * (p.common.J : ℝ) * Real.log _ = (p.common.J : ℝ) * (A.Cgrid * Real.log _) := by ring
    _ ≤ (p.common.J : ℝ) * (p.common.L1 / 2) := this
    _ = p.common.L1 / 2 * (p.common.J : ℝ) := by ring
    _ ≤ _ := p.common.retainedCal_half_L1_mul_J_le_Jval

/-! ### Estimate errors (`eq:val-grid`, second condition) -/

theorem _root_.SqrtDiffusion.Parameters.Common.retainedCal_one_le_log_Jval (p : Common) (A : RetainedAnalysis)
    (hc : RetainedCalibration p.constants A) : 1 ≤ Real.log (p.retainedCalJval : ℝ) := by
  have hL1 := p.retainedCal_hundred_le_L1 A hc
  have hC0 := p.constants.one_le_C0
  have hJ : (8 : ℝ) ≤ p.retainedCalJval := by
    have := p.retainedCal_Jval_bounds.1
    nlinarith
  have hlog8 : 1 < Real.log 8 := by
    have h := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 7)
    norm_num at h
    linarith
  exact hlog8.le.trans (Real.log_le_log (by norm_num) hJ)

/-- **Second condition of `eq:val-grid`**: with `ε = ε_h` and `ε_est = K_est E_h`,
`ε_est ≤ ε_h/(C_est log J_val)` (`E_h log J_val ≪_log ε_h`). -/
theorem retainedCal_estimate_margin (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) (h : ℝ) :
    A.Kest * p.retainedCalE h * (A.Cest * Real.log (p.common.retainedCalJval : ℝ)) ≤
      p.epsilon h := by
  have hL1 := p.common.one_lt_L1
  have hL2 := p.common.L2_pos
  have hC0 := p.common.constants.one_le_C0
  have hKest := A.Kest_nonneg
  have hCest := A.Cest_pos
  have hE := p.retainedCal_E_le h
  have hε := p.epsilon_pos h
  have hlogJ := p.common.retainedCal_log_Jval_le
  have hlogJ0 := p.common.retainedCal_log_Jval_nonneg
  have hK : 2 * A.Kest * A.Cest * c.C0 ≤ p.common.L1 := by
    have h1 : 2 * A.Kest * A.Cest * c.C0 ≤ retainedKmaster c A := by
      unfold retainedKmaster
      have := A.one_le_Kl
      have : 0 ≤ 4 * c.Cclip ^ 2 := by positivity
      have : 0 ≤ 16 * (A.Kl ^ 2 + 1) * (c.C0 + 1) ^ 2 := by positivity
      linarith
    have := p.common.retainedCal_K_le_θ A hc h1
    have := A.θ_le_one
    nlinarith
  have habs := p.common.retainedCal_absorb (X := 1 / p.common.L2) (K := 2 * A.Kest * A.Cest * c.C0)
    (θ := 1) (e := 1) (m := 2) (by positivity) (by simp) (by
      have : 2 * (A.ml + A.COmega + 4) ≤ p.common.constants.CL2 := hc.2.1
      omega) one_pos (by simpa using hK)
  have hmain : A.Kest * p.retainedCalE h * (A.Cest * Real.log (p.common.retainedCalJval : ℝ)) ≤
      A.Kest * (p.epsilon h / p.common.L2) * (A.Cest * (2 * (p.common.constants.C0 * p.common.L1 ^ 2))) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hE hKest
    · exact mul_le_mul_of_nonneg_left hlogJ hCest.le
    · exact mul_nonneg hCest.le hlogJ0
    · positivity
  calc _ ≤ _ := hmain
    _ = p.epsilon h * ((2 * A.Kest * A.Cest * c.C0) * p.common.L1 ^ 2 * (1 / p.common.L2)) := by
        change _ = p.epsilon h * ((2 * A.Kest * A.Cest * p.common.constants.C0) * p.common.L1 ^ 2 * (1 / p.common.L2))
        field_simp
    _ ≤ p.epsilon h * 1 := mul_le_mul_of_nonneg_left (by simpa using habs) hε.le
    _ = _ := mul_one _

theorem retainedCal_estimate_margin_div (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) (h : ℝ) :
    A.Kest * p.retainedCalE h ≤
      p.epsilon h / (A.Cest * Real.log (p.common.retainedCalJval : ℝ)) := by
  have hpos : 0 < A.Cest * Real.log (p.common.retainedCalJval : ℝ) :=
    mul_pos A.Cest_pos (lt_of_lt_of_le one_pos (p.common.retainedCal_one_le_log_Jval A hc))
  rw [le_div_iff₀ hpos]
  exact p.retainedCal_estimate_margin A hc h

/-- `E_h log J_val ≪_log ε_h`: `K 𝔏₁^m E_h log J_val ≤ θ ε_h`, with the generic loss. -/
theorem retainedCal_E_log_Jval_margin (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) (h : ℝ) :
    A.Kl * p.common.L1 ^ A.ml * (p.retainedCalE h * Real.log (p.common.retainedCalJval : ℝ)) ≤
      A.θ * p.epsilon h := by
  have hL2 := p.common.L2_pos
  have hC0 := p.common.constants.one_le_C0
  have hE := p.retainedCal_E_le h
  have hε := p.epsilon_pos h
  have hlogJ := p.common.retainedCal_log_Jval_le
  have hlogJ0 := p.common.retainedCal_log_Jval_nonneg
  have hE0 := p.retainedCal_E_nonneg h
  have hK : 2 * A.Kl * c.C0 ≤ retainedKmaster c A := by
    unfold retainedKmaster
    have := A.one_le_Kl
    have ha : 2 * A.Kl ≤ A.Kl ^ 2 + 1 := by nlinarith [sq_nonneg (A.Kl - 1)]
    have hb : c.C0 ≤ (c.C0 + 1) ^ 2 := by nlinarith [c.one_le_C0]
    have hab : 2 * A.Kl * c.C0 ≤ (A.Kl ^ 2 + 1) * (c.C0 + 1) ^ 2 :=
      mul_le_mul ha hb (by linarith [c.one_le_C0]) (by positivity)
    have hh : 2 * A.Kl * c.C0 ≤ 16 * (A.Kl ^ 2 + 1) * (c.C0 + 1) ^ 2 := by
      have : 0 ≤ (A.Kl ^ 2 + 1) * (c.C0 + 1) ^ 2 := by positivity
      nlinarith
    have : 0 ≤ 4 * c.Cclip ^ 2 := by positivity
    have : 0 ≤ 2 * A.Kest * A.Cest * c.C0 := by
      have := A.Kest_nonneg; have := A.Cest_pos; positivity
    linarith
  have habs := p.common.retainedCal_absorb (X := 1 / p.common.L2) (K := 2 * A.Kl * c.C0)
    (θ := A.θ) (e := 1) (m := A.ml + 2) (by positivity) (by simp) (by
      have : 2 * (A.ml + A.COmega + 4) ≤ p.common.constants.CL2 := hc.2.1
      omega) A.θ_pos (p.common.retainedCal_K_le_θ A hc hK)
  have h1 : p.retainedCalE h * Real.log (p.common.retainedCalJval : ℝ) ≤
      (p.epsilon h / p.common.L2) * (2 * (p.common.constants.C0 * p.common.L1 ^ 2)) :=
    mul_le_mul hE hlogJ hlogJ0 (by positivity)
  calc A.Kl * p.common.L1 ^ A.ml * (p.retainedCalE h * Real.log (p.common.retainedCalJval : ℝ))
      ≤ A.Kl * p.common.L1 ^ A.ml * ((p.epsilon h / p.common.L2) *
          (2 * (p.common.constants.C0 * p.common.L1 ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith [A.one_le_Kl]) (pow_pos p.common.L1_pos _).le)
    _ = p.epsilon h * ((2 * A.Kl * c.C0) * p.common.L1 ^ (A.ml + 2) * (1 / p.common.L2)) := by
        change _ = p.epsilon h * ((2 * A.Kl * p.common.constants.C0) * p.common.L1 ^ (A.ml + 2) * (1 / p.common.L2))
        rw [pow_add]; field_simp
    _ ≤ p.epsilon h * A.θ := mul_le_mul_of_nonneg_left habs hε.le
    _ = _ := by ring

/-! ### The wide-ellipse residual margin and the startup -/

/-- **The displayed bound of "Counts and allowances"** (Appendix `app:parameters`):
`(𝔡₂𝔏₂)^C (ρ_*^{1-J} + 4^{-K_Pic} + τ₀/h) ≤ ε_h/(C log J_val)`, with `ρ_* = 1.04 = 26/25`,
`K_Pic = J = ⌈C₀𝔏₁⌉` (`Common.J`), `τ₀ = h 2^{-J}` (`ReferenceSchedule.startup`), `C = C_res`,
exponent `Cpoly`; every `h ∈ (0, h_c]`.  Consumer: `prop:approximate-exact-counterpart` with
`eq:wide-residual-estimate`, and `eq:completeness-hypotheses` in `prop:predictor-certificate`(iii). -/
theorem retainedCal_wide_residual_margin (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    (p.common.d2 * p.common.L2) ^ A.Cpoly *
        ((((26 / 25 : ℝ) ^ (p.common.J - 1))⁻¹) + ((4 : ℝ) ^ p.common.J)⁻¹ + p.startup h / h) ≤
      p.epsilon h / (A.Cres * Real.log (p.common.retainedCalJval : ℝ)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 26 / 25 := ⟨_, rfl⟩
  rw [← hρ]
  have hρ1 : 1 < ρ := by rw [hρ]; norm_num
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ1
  have hL1 := p.common.one_lt_L1
  have hL2 := p.common.one_lt_L2
  have hd := p.common.one_lt_d2
  have hC0 := p.common.constants.one_le_C0
  have hCres := A.one_le_Cres
  have hε := p.epsilon_pos h
  have hlam := retainedLambda_pos c
  have hlamle := retainedLambda_le c
  have hlamρ : retainedLambda c = c.C0 * Real.log ρ := by unfold retainedLambda; rw [hρ]
  set lam : ℝ := retainedLambda c with hlamdef
  have hJ1 := p.common.retainedCal_one_le_J
  have hJge := p.common.J_bounds.1
  set J : ℕ := p.common.J with hJdef
  -- exponentials
  have hρJ : Real.exp (lam * p.common.L1) ≤ ρ ^ J := by
    have h1 : lam * p.common.L1 ≤ (J : ℝ) * Real.log ρ := by
      have : lam * p.common.L1 = (p.common.constants.C0 * p.common.L1) * Real.log ρ := by
        rw [hlamρ]; change c.C0 * Real.log ρ * p.common.L1 = (c.C0 * p.common.L1) * Real.log ρ; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hJge hlogρ.le
    calc Real.exp (lam * p.common.L1) ≤ Real.exp ((J : ℝ) * Real.log ρ) := Real.exp_le_exp.mpr h1
      _ = ρ ^ J := by
        rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]
  have hexp_pos : 0 < Real.exp (lam * p.common.L1) := Real.exp_pos _
  have hinv : (ρ ^ J)⁻¹ ≤ Real.exp (-(lam * p.common.L1)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ hexp_pos hρJ
  have hρJpos : 0 < ρ ^ J := pow_pos (by linarith) _
  have t1 : (ρ ^ (J - 1))⁻¹ ≤ 2 * Real.exp (-(lam * p.common.L1)) := by
    have hJp : 1 ≤ J := by exact_mod_cast hJ1
    have : ρ ^ J = ρ ^ (J - 1) * ρ := by rw [← pow_succ]; congr 1; omega
    have e : (ρ ^ (J - 1))⁻¹ = ρ * (ρ ^ J)⁻¹ := by
      rw [this]; field_simp
    rw [e]
    have : ρ ≤ 2 := by rw [hρ]; norm_num
    exact mul_le_mul this hinv (by positivity) (by norm_num)
  have t2 : ((4 : ℝ) ^ J)⁻¹ ≤ Real.exp (-(lam * p.common.L1)) := by
    refine le_trans ?_ hinv
    apply inv_anti₀ hρJpos
    exact pow_le_pow_left₀ (by linarith) (by rw [hρ]; norm_num) J
  have t3 : p.startup h / h ≤ Real.exp (-(lam * p.common.L1)) := by
    have hst : p.startup h / h = ((2 : ℝ) ^ J)⁻¹ := by
      show (h / 2 ^ p.common.J) / h = _
      rw [← hJdef]; field_simp
    rw [hst]
    refine le_trans ?_ hinv
    apply inv_anti₀ hρJpos
    exact pow_le_pow_left₀ (by linarith) (by rw [hρ]; norm_num) J
  have hS : ((ρ ^ (J - 1))⁻¹) + ((4 : ℝ) ^ J)⁻¹ + p.startup h / h ≤
      4 * Real.exp (-(lam * p.common.L1)) := by linarith
  -- the polynomial factor
  obtain ⟨QQ, hQQdef⟩ : ∃ QQ : ℝ, QQ = (8 * A.Cres * c.C0) * (((p.common.d2 * p.common.L2) ^ A.Cpoly) *
      p.common.L1 ^ 2 * p.common.L2 ^ 2) := ⟨_, rfl⟩
  have hQQpos : 0 < QQ := by rw [hQQdef]; positivity
  have hlogQQ : Real.log QQ ≤ lam * p.common.L1 := by
    have hlogd2 := p.common.retainedCal_log_d2_le
    have hL2e := p.common.retainedCal_log_L2
    have hL0 := p.common.retainedCal_L0_eq
    have hlogL1 := p.common.retainedCal_log_L1_nonneg
    have hd2p : 0 < p.common.d2 := p.common.d2_pos
    have hlogQQ' : Real.log QQ = Real.log (8 * A.Cres * c.C0) +
        (A.Cpoly * (Real.log p.common.d2 + Real.log p.common.L2) + 2 * Real.log p.common.L1 +
          2 * Real.log p.common.L2) := by
      have hX : 0 < (p.common.d2 * p.common.L2) ^ A.Cpoly := by positivity
      have e1 : Real.log (((p.common.d2 * p.common.L2) ^ A.Cpoly) * p.common.L1 ^ 2 *
          p.common.L2 ^ 2) = A.Cpoly * (Real.log p.common.d2 + Real.log p.common.L2) +
            2 * Real.log p.common.L1 + 2 * Real.log p.common.L2 := by
        rw [Real.log_mul (mul_pos hX (by positivity)).ne' (by positivity),
          Real.log_mul hX.ne' (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_mul hd2p.ne' p.common.L2_pos.ne']
        push_cast
        ring
      rw [hQQdef, Real.log_mul (by positivity) (by positivity), e1]
    obtain ⟨_, _, _, _, _, _, h7, h8, h9⟩ := hc
    have hCL1pos : 0 < p.common.constants.CL1 := by linarith [p.common.constants.one_le_CL1]
    have hL1ge : p.common.constants.CL1 ≤ p.common.L1 := p.common.retainedCal_CL1_le_L1
    have hB2 : 0 ≤ retainedWideB c A := by unfold retainedWideB; positivity
    have hbud := retainedCal_log_budget (A := retainedWideA c A) (B := retainedWideB c A)
      (θ := lam / 2) (x := p.common.L1) hB2 (by positivity) hL1.le
      (by
        have : 2 * retainedWideA c A / (lam / 2) = 4 * retainedWideA c A / lam := by
          field_simp; ring
        rw [this]; exact h8.trans hL1ge)
      (by
        have : 4 * retainedWideB c A / (lam / 2) = 8 * retainedWideB c A / lam := by
          field_simp; ring
        rw [this]; exact h9.trans hL1ge)
    have hCp : (A.Cpoly : ℝ) * p.common.L0 ≤ lam / 2 * p.common.L1 := by
      rw [hL0, mul_div_assoc', div_le_iff₀ hCL1pos]
      have h7' : 2 * (A.Cpoly : ℝ) / lam ≤ p.common.constants.CL1 := h7
      rw [div_le_iff₀ hlam] at h7'
      nlinarith
    rw [hlogQQ', hL2e]
    have hd2' : Real.log p.common.d2 ≤ p.common.L0 + 1 + ((c.CL2 : ℝ) + 1) * Real.log p.common.L1 := hlogd2
    have hCp0 : (0 : ℝ) ≤ A.Cpoly := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hd2' hCp0
    unfold retainedWideA retainedWideB at hbud
    show Real.log (8 * A.Cres * c.C0) + (A.Cpoly * (Real.log p.common.d2 +
      (c.CL2 : ℝ) * Real.log p.common.L1) + 2 * Real.log p.common.L1 +
        2 * ((c.CL2 : ℝ) * Real.log p.common.L1)) ≤ lam * p.common.L1
    linarith
  have hQQexp : QQ * Real.exp (-(lam * p.common.L1)) ≤ 1 := by
    have : QQ = Real.exp (Real.log QQ) := (Real.exp_log hQQpos).symm
    calc QQ * Real.exp (-(lam * p.common.L1)) = Real.exp (Real.log QQ) * Real.exp (-(lam * p.common.L1)) := by
          rw [← this]
      _ = Real.exp (Real.log QQ - lam * p.common.L1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  -- assemble
  have hlogJ := p.common.retainedCal_log_Jval_le
  have hlogJ0 := p.common.retainedCal_log_Jval_nonneg
  have hlogJ1 := p.common.retainedCal_one_le_log_Jval A hc
  have hpos : 0 < A.Cres * Real.log (p.common.retainedCalJval : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  have hPoly : 0 ≤ (p.common.d2 * p.common.L2) ^ A.Cpoly := by positivity
  have h1 : (p.common.d2 * p.common.L2) ^ A.Cpoly *
      (((ρ ^ (J - 1))⁻¹) + ((4 : ℝ) ^ J)⁻¹ + p.startup h / h) *
        (A.Cres * Real.log (p.common.retainedCalJval : ℝ)) ≤
      (p.common.d2 * p.common.L2) ^ A.Cpoly * (4 * Real.exp (-(lam * p.common.L1))) *
        (A.Cres * (2 * (p.common.constants.C0 * p.common.L1 ^ 2))) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hS hPoly
    · exact mul_le_mul_of_nonneg_left hlogJ (by positivity)
    · positivity
    · positivity
  have h2 : (p.common.d2 * p.common.L2) ^ A.Cpoly * (4 * Real.exp (-(lam * p.common.L1))) *
        (A.Cres * (2 * (p.common.constants.C0 * p.common.L1 ^ 2))) =
      (QQ * Real.exp (-(lam * p.common.L1))) * (1 / p.common.L2 ^ 2) := by
    rw [hQQdef, show c.C0 = p.common.constants.C0 from rfl]
    field_simp
    ring
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ 1 * (1 / p.common.L2 ^ 2) :=
        mul_le_mul_of_nonneg_right hQQexp (by positivity)
    _ ≤ p.epsilon h := by simpa using p.retainedCal_inv_sq_le_epsilon hhi

/-- The same bound is at most `ε_h` (`C log J_val ≥ 1`). -/
theorem retainedCal_wide_residual_margin_le (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    (p.common.d2 * p.common.L2) ^ A.Cpoly *
        ((((26 / 25 : ℝ) ^ (p.common.J - 1))⁻¹) + ((4 : ℝ) ^ p.common.J)⁻¹ + p.startup h / h) ≤
      p.epsilon h := by
  refine (p.retainedCal_wide_residual_margin A hc hh hhi).trans ?_
  have h1 := p.common.retainedCal_one_le_log_Jval A hc
  have h2 := A.one_le_Cres
  have hε := p.epsilon_pos h
  rw [div_le_iff₀ (by positivity)]
  have h3 : 1 ≤ A.Cres * Real.log (p.common.retainedCalJval : ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hε.le]

/-- **Startup hypothesis (c) of `lem:residual-validation`**: `τ₀ 𝔡₂^{3/2} ≪ ε_h/log J_val`; here the
stronger `τ₀ 𝔡₂² ≤ ε_h/(C_res log J_val)` (`τ₀ = h e^{-C₀𝔏₁}`, `h ≤ h_c ≤ 1`, `C_poly ≥ 2`). -/
theorem retainedCal_startup_margin (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    p.startup h * p.common.d2 ^ 2 ≤
      p.epsilon h / (A.Cres * Real.log (p.common.retainedCalJval : ℝ)) := by
  refine le_trans ?_ (p.retainedCal_wide_residual_margin A hc hh hhi)
  have hd := p.common.one_lt_d2
  have hL2 := p.common.one_lt_L2
  have hh1 : h ≤ 1 := hhi.trans p.retainedCal_hC_le_one
  have hc2 := A.two_le_Cpoly
  have hstart : p.startup h / h ≥ 0 := div_nonneg (p.startup_pos hh).le hh.le
  have hdL : 1 ≤ p.common.d2 * p.common.L2 := by nlinarith
  have hpow : p.common.d2 ^ 2 ≤ (p.common.d2 * p.common.L2) ^ A.Cpoly := by
    calc p.common.d2 ^ 2 ≤ (p.common.d2 * p.common.L2) ^ 2 := by
          apply pow_le_pow_left₀ p.common.d2_pos.le
          nlinarith
      _ ≤ (p.common.d2 * p.common.L2) ^ A.Cpoly := pow_le_pow_right₀ hdL hc2
  have h1 : p.startup h ≤ p.startup h / h := by
    rw [le_div_iff₀ hh]
    have := p.startup_pos hh
    nlinarith
  have hpos1 : 0 ≤ ((26 / 25 : ℝ) ^ (p.common.J - 1))⁻¹ := by positivity
  have hpos2 : 0 ≤ ((4 : ℝ) ^ p.common.J)⁻¹ := by positivity
  calc p.startup h * p.common.d2 ^ 2 = p.common.d2 ^ 2 * p.startup h := by ring
    _ ≤ (p.common.d2 * p.common.L2) ^ A.Cpoly * (p.startup h / h) :=
        mul_le_mul hpow h1 (p.startup_pos hh).le (by positivity)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith

end ReferenceSchedule
end SqrtDiffusion.Parameters
