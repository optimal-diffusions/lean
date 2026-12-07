import SqrtDiffusion.Parameters.DirectFineResidualCalibration
import SqrtDiffusion.Algorithm.Execution.FineDerivative

/-! # Numerical budgets of the direct fine step on the exact schedule (T4 / F4)

Consequences of `DirectFineResidualCalibration` for the actual exact-schedule quantities
(`ExactSchedule`, `Common`), with `J = p.common.J`, `N = J - 1`, `h_f = p.hF = 1/(𝔏₂⁴ d₂)`, `d₂ = 𝔏₂ d₁`:

* the cube condition `J³ h d₁ ≤ fineSmallness cm Cm N` for every shortened step `0 < h ≤ h_f`
  (`J³ h_f d₁ = J³ 𝔏₂⁻⁵`, `directFine_cube_condition`);
* the residual margin `202 (1+2N) A h d₁^{3/2} (25/26)^N ≤ ε_h / 4`, `ε_h = p.epsilon h`
  (`directFine_residual_budget`);
* the derivative margin `Λ · 2 A h d₁^{3/2} ≤ 𝔏₁² h_f d₂^{3/2}`, i.e. `C_Ω = 2` (`directFine_derivative_budget`);
* `D d₁ ≤ D L_h` with `L_h = p.tolerance h = d₂` (`directFine_covariance_budget`).

Nothing is assumed about any posterior: these are inequalities between the schedule's closed-form quantities.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Algorithm.Execution Predictor Posterior

theorem lebesgueLog_le_three_mul_of_two_le {N : ℕ} (hJ : 2 ≤ N + 1) :
    lebesgueLog N ≤ 3 * ((N + 1 : ℕ) : ℝ) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
  unfold lebesgueLog
  push_cast
  linarith

namespace Common
variable (p : Common)

theorem directFine_CL1_le_L1 : p.constants.CL1 ≤ p.L1 := by
  have h := mul_le_mul_of_nonneg_left p.one_lt_L0.le
    (show 0 ≤ p.constants.CL1 by linarith [p.constants.one_le_CL1])
  simpa [L1] using h

theorem directFine_log_L1_le : Real.log p.L1 ≤ Real.log p.constants.CL1 + p.L0 := by
  rw [L1, Real.log_mul (by linarith [p.constants.one_le_CL1]) (ne_of_gt p.L0_pos)]
  linarith [Real.log_le_sub_one_of_pos p.L0_pos]

theorem directFine_log_d1_le : Real.log p.d1 ≤ p.L0 + Real.log 2 + Real.log p.L1 := by
  have hd : p.d1 ≤ (p.problem.d : ℝ) * (2 * p.L1) := p.reservation_d1_le.trans
    (mul_le_mul_of_nonneg_left (by linarith [p.one_lt_L1]) (Nat.cast_nonneg _))
  have hb := Real.log_le_log p.d1_pos hd
  have hL := p.L1_pos
  rw [Real.log_mul (ne_of_gt p.reservation_d_pos) (by positivity : 2 * p.L1 ≠ 0),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt p.L1_pos)] at hb
  linarith [p.reservation_log_inputs.1]

theorem directFine_J_le : (p.J : ℝ) ≤ (p.constants.C0 + 1) * p.L1 := by
  have hj := p.J_bounds.2
  have hL := p.one_lt_L1
  nlinarith

theorem directFine_log_J_le : Real.log (p.J : ℝ) ≤ Real.log (p.constants.C0 + 1) + Real.log p.L1 := by
  have hj : (0 : ℝ) < p.J := by exact_mod_cast p.J_pos
  have hb := Real.log_le_log hj p.directFine_J_le
  rwa [Real.log_mul (by linarith [p.constants.one_le_C0]) (ne_of_gt p.L1_pos)] at hb

variable {cm Cm : ℝ} (hc : DirectFineResidualCalibration p.constants cm Cm)
include hc

private theorem directFine_log_allocation {C B r : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hBcap : B ≤ directFineResidualLogCoefficient)
    (hA : C + B + r ≤ directFineResidualLogConstant p.constants cm Cm) :
    C + B * Real.log p.L1 + r * p.L0 ≤ directFineResidualRate * (p.J : ℝ) := by
  have hlog : 0 ≤ Real.log p.constants.CL1 := Real.log_nonneg p.constants.one_le_CL1
  have hsmall : 0 ≤ C + B * Real.log p.constants.CL1 := by positivity
  have hL0 := p.one_lt_L0.le
  have hmul := mul_le_mul_of_nonneg_left p.directFine_log_L1_le hB
  have hconst := mul_le_mul_of_nonneg_left hL0 hsmall
  have hcap := mul_le_mul_of_nonneg_right hBcap hlog
  have hfull : C + B + r + B * Real.log p.constants.CL1 ≤
      directFineResidualLogConstant p.constants cm Cm +
        directFineResidualLogCoefficient * Real.log p.constants.CL1 := by linarith
  calc _ ≤ (C + B * Real.log p.constants.CL1) * p.L0 + (B + r) * p.L0 := by nlinarith
       _ = (C + B + r + B * Real.log p.constants.CL1) * p.L0 := by ring
       _ ≤ (directFineResidualLogConstant p.constants cm Cm +
          directFineResidualLogCoefficient * Real.log p.constants.CL1) * p.L0 :=
          mul_le_mul_of_nonneg_right hfull p.L0_pos.le
       _ ≤ (directFineResidualRate * p.constants.C0 * p.constants.CL1) * p.L0 :=
          mul_le_mul_of_nonneg_right hc.2.2.2 p.L0_pos.le
       _ = directFineResidualRate * (p.constants.C0 * p.L1) := by rw [L1]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left p.J_bounds.1 directFineResidualRate_pos.le

omit hc in
theorem two_le_J_of_scale : 2 ≤ p.J := by
  have hb : 1 < p.constants.C0 * p.L1 := by
    nlinarith [p.constants.one_le_C0, p.one_lt_L1]
  have hj := p.J_bounds.1
  by_contra hn
  have hh : p.J ≤ 1 := by omega
  have hc' : (p.J : ℝ) ≤ 1 := by exact_mod_cast hh
  linarith

/-- The logarithmic budget `log(808(1+A)) + log(1 + 2N) + (log d₁)/2 ≤ log(26/25) N`, `N = J - 1`. -/
theorem directFine_residual_log_budget (hcm : 0 < cm) (hCm : 1 ≤ Cm) :
    Real.log (directFineResidualPrefactor cm Cm) + Real.log (1 + 2 * ((p.J - 1 : ℕ) : ℝ)) +
      Real.log p.d1 / 2 ≤ directFineResidualRate * ((p.J - 1 : ℕ) : ℝ) := by
  have hJ2 := p.two_le_J_of_scale
  have hN : ((p.J - 1 : ℕ) : ℝ) = (p.J : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hJ1 : (1 : ℝ) ≤ p.J := by exact_mod_cast (by omega : 1 ≤ p.J)
  have hCnn : 0 ≤ Real.log (directFineResidualPrefactor cm Cm) + 3 * Real.log 2 / 2 +
      Real.log (p.constants.C0 + 1) + directFineResidualRate := by
    have h1 := Real.log_nonneg (directFineResidualPrefactor_one_le hcm hCm)
    have h2 := Real.log_nonneg (show 1 ≤ p.constants.C0 + 1 by linarith [p.constants.one_le_C0])
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h4 := directFineResidualRate_pos
    positivity
  have hb := p.directFine_log_allocation hc hCnn (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    (show (3 / 2 : ℝ) ≤ directFineResidualLogCoefficient by unfold directFineResidualLogCoefficient; rfl)
    (r := 1 / 2) (by unfold directFineResidualLogConstant; linarith)
  have hJpos : (0 : ℝ) < p.J := by linarith
  have h2J : 1 + 2 * ((p.J : ℝ) - 1) ≤ 2 * (p.J : ℝ) := by linarith
  have hlog1 : Real.log (1 + 2 * ((p.J : ℝ) - 1)) ≤ Real.log 2 + Real.log (p.J : ℝ) := by
    rw [← Real.log_mul (by norm_num) (ne_of_gt hJpos)]
    exact Real.log_le_log (by linarith) h2J
  have hd := p.directFine_log_d1_le
  have hj := p.directFine_log_J_le
  rw [hN]
  have hr := directFineResidualRate_pos
  nlinarith

end Common

namespace Common
theorem directFine_L1_le_L2 (p : Common) : p.L1 ≤ p.L2 := by
  unfold L2
  exact le_self_pow₀ p.one_lt_L1.le (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one p.constants.one_le_CL2))

theorem directFine_d1_le_d2 (p : Common) : p.d1 ≤ p.d2 := by
  have := p.one_lt_L2
  have := p.d1_pos
  unfold d2
  nlinarith
end Common

namespace ExactSchedule
variable {c : Constants} {data : ProblemData} (p : ExactSchedule c data)

theorem hF_eq : p.hF = 1 / (p.common.L2 ^ 4 * p.common.d2) := by
  have hd := p.common.d2_pos
  unfold hF hC
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hd.le]
  ring

/-- The fine scale: `h_f d₁ = 𝔏₂⁻⁵`. -/
theorem hF_mul_d1 : p.hF * p.common.d1 = 1 / p.common.L2 ^ 5 := by
  have hL := p.common.L2_pos
  have hd := p.common.d1_pos
  have hd2 : p.common.d2 = p.common.L2 * p.common.d1 := rfl
  rw [hF_eq, hd2]
  field_simp

/-- On a fine interval the covariance tolerance is `L_h = d₂`. -/
theorem fine_tolerance_eq_d2 {h : ℝ} (hh : h ≤ p.hF) : p.tolerance h = p.common.d2 := by
  have hL := p.common.L2_pos
  have hd := p.common.d2_pos
  rw [p.fine_tolerance hh, hF_eq]
  field_simp

/-- On a fine interval `ε_h ≥ 1/𝔏₂`: `ε_h² = η d₂ = √d₂ / 𝔏₂²`. -/
theorem fine_epsilon_lower {h : ℝ} (hh : h ≤ p.hF) : 1 / p.common.L2 ≤ p.epsilon h := by
  have hL := p.common.L2_pos
  have hd := p.common.d2_pos
  have hs : 1 ≤ Real.sqrt p.common.d2 := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ p.common.d2 from p.common.one_lt_d2.le)
  have hs0 : 0 < Real.sqrt p.common.d2 := by linarith
  have hss : Real.sqrt p.common.d2 * Real.sqrt p.common.d2 = p.common.d2 :=
    Real.mul_self_sqrt hd.le
  apply (sq_le_sq₀ (by positivity : 0 ≤ 1 / p.common.L2) (p.epsilon_pos h).le).mp
  rw [p.epsilon_sq, p.fine_tolerance_eq_d2 hh]
  have he : p.eta = 1 / (p.common.L2 ^ 2 * Real.sqrt p.common.d2) := rfl
  rw [he]
  have : 1 / (p.common.L2 ^ 2 * Real.sqrt p.common.d2) * p.common.d2 =
      Real.sqrt p.common.d2 / p.common.L2 ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-p.common.L2 ^ 2) * hss
  rw [this, div_pow, one_pow]
  exact div_le_div_of_nonneg_right hs (by positivity)

variable {cm Cm : ℝ} (hc : DirectFineResidualCalibration p.common.constants cm Cm)
  (hcm : 0 < cm) (hCm : 1 ≤ Cm)
include hc hcm hCm

/-- **The cube condition on the exact fine scale**: `J³ h d₁ ≤ fineSmallness cm Cm (J - 1)` for every
shortened step `0 < h ≤ h_f`. -/
theorem directFine_cube_condition {h : ℝ} (hh : h ≤ p.hF) :
    ((p.common.J : ℕ) : ℝ) ^ 3 * (h * p.common.d1) ≤ fineSmallness cm Cm (p.common.J - 1) := by
  have hJ2 := p.common.two_le_J_of_scale
  have hL1 := p.common.one_lt_L1
  have hL12 := p.common.directFine_L1_le_L2
  have hCL := p.common.directFine_CL1_le_L1
  have hJL := p.common.directFine_J_le
  have hbase := fineSmallnessBase_pos hcm hCm
  have hD : 0 < fineLocalCovConstant cm Cm := by
    unfold fineLocalCovConstant
    have : 0 < Cm := by linarith
    positivity
  have hJ0 : (0 : ℝ) < p.common.J := by exact_mod_cast (by omega : 0 < p.common.J)
  have hd1 := p.common.d1_pos
  have hL2pos := p.common.L2_pos
  have hL1pos := p.common.L1_pos
  have hC0 : 0 ≤ p.common.constants.C0 + 1 := by linarith [p.common.constants.one_le_C0]
  have hL25 : p.common.L1 ^ 5 ≤ p.common.L2 ^ 5 := pow_le_pow_left₀ hL1pos.le hL12 5
  have hL1_54 : p.common.L1 ^ 4 ≤ p.common.L1 ^ 5 := pow_le_pow_right₀ hL1.le (by norm_num)
  have hx : ((p.common.J : ℕ) : ℝ) ^ 3 * (h * p.common.d1) ≤
      ((p.common.J : ℕ) : ℝ) ^ 3 * (1 / p.common.L2 ^ 5) := by
    rw [← p.hF_mul_d1]
    have : h * p.common.d1 ≤ p.hF * p.common.d1 := mul_le_mul_of_nonneg_right hh hd1.le
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine hx.trans (fineSmallness_ge ?_ ?_)
  · -- first five conditions
    have e1 : ((p.common.J : ℕ) : ℝ) ^ 3 ≤ ((p.common.constants.C0 + 1) * p.common.L1) ^ 3 :=
      pow_le_pow_left₀ hJ0.le hJL 3
    have e2 : (p.common.constants.C0 + 1) ^ 3 * p.common.L1 ^ 3 ≤
        (fineSmallnessBase cm Cm * p.common.constants.CL1) * p.common.L1 ^ 3 :=
      mul_le_mul_of_nonneg_right hc.1 (by positivity)
    have e3 : (fineSmallnessBase cm Cm * p.common.constants.CL1) * p.common.L1 ^ 3 ≤
        (fineSmallnessBase cm Cm * p.common.L1) * p.common.L1 ^ 3 := by gcongr
    have e4 : (fineSmallnessBase cm Cm * p.common.L1) * p.common.L1 ^ 3 =
        fineSmallnessBase cm Cm * p.common.L1 ^ 4 := by ring
    have e5 : fineSmallnessBase cm Cm * p.common.L1 ^ 4 ≤ fineSmallnessBase cm Cm * p.common.L2 ^ 5 :=
      mul_le_mul_of_nonneg_left (hL1_54.trans hL25) hbase.le
    have : ((p.common.J : ℕ) : ℝ) ^ 3 ≤ fineSmallnessBase cm Cm * p.common.L2 ^ 5 := by
      calc _ ≤ ((p.common.constants.C0 + 1) * p.common.L1) ^ 3 := e1
        _ = (p.common.constants.C0 + 1) ^ 3 * p.common.L1 ^ 3 := mul_pow _ _ _
        _ ≤ _ := e2.trans (e3.trans (e4.le.trans e5))
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact this
  · -- the Lebesgue condition
    have hΛ : lebesgueLog (p.common.J - 1) ≤ 3 * (p.common.J : ℝ) := by
      have := lebesgueLog_le_three_mul_of_two_le (N := p.common.J - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hΛ1 := one_le_lebesgueLog (p.common.J - 1)
    have e1 : ((p.common.J : ℕ) : ℝ) ^ 4 ≤ ((p.common.constants.C0 + 1) * p.common.L1) ^ 4 :=
      pow_le_pow_left₀ hJ0.le hJL 4
    have e2 : 15 * fineLocalCovConstant cm Cm * ((p.common.constants.C0 + 1) * p.common.L1) ^ 4 ≤
        4 * p.common.L1 ^ 5 := by
      rw [mul_pow]
      calc 15 * fineLocalCovConstant cm Cm * ((p.common.constants.C0 + 1) ^ 4 * p.common.L1 ^ 4)
          = (15 * fineLocalCovConstant cm Cm * (p.common.constants.C0 + 1) ^ 4) * p.common.L1 ^ 4 := by ring
        _ ≤ (4 * p.common.constants.CL1) * p.common.L1 ^ 4 := mul_le_mul_of_nonneg_right hc.2.1 (by positivity)
        _ ≤ (4 * p.common.L1) * p.common.L1 ^ 4 := by gcongr
        _ = 4 * p.common.L1 ^ 5 := by ring
    have key : ((p.common.J : ℕ) : ℝ) ^ 3 * (5 * lebesgueLog (p.common.J - 1) * fineLocalCovConstant cm Cm) ≤
        4 * p.common.L2 ^ 5 := by
      calc ((p.common.J : ℕ) : ℝ) ^ 3 * (5 * lebesgueLog (p.common.J - 1) * fineLocalCovConstant cm Cm)
          ≤ ((p.common.J : ℕ) : ℝ) ^ 3 * (5 * (3 * (p.common.J : ℝ)) * fineLocalCovConstant cm Cm) := by
            gcongr
        _ = 15 * fineLocalCovConstant cm Cm * ((p.common.J : ℕ) : ℝ) ^ 4 := by ring
        _ ≤ 15 * fineLocalCovConstant cm Cm * ((p.common.constants.C0 + 1) * p.common.L1) ^ 4 := by gcongr
        _ ≤ 4 * p.common.L1 ^ 5 := e2
        _ ≤ 4 * p.common.L2 ^ 5 := by gcongr
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- The product bound `808 (1+A) (1+2N) √d₁ (25/26)^N ≤ 1`, `N = J - 1` (exponentiated logarithmic budget). -/
theorem directFine_residual_pow_budget :
    directFineResidualPrefactor cm Cm * (1 + 2 * ((p.common.J - 1 : ℕ) : ℝ)) * Real.sqrt p.common.d1 *
      (25 / 26 : ℝ) ^ (p.common.J - 1) ≤ 1 := by
  set N := p.common.J - 1 with hNdef
  have hpref : 1 ≤ directFineResidualPrefactor cm Cm := directFineResidualPrefactor_one_le hcm hCm
  have hd1 := p.common.d1_pos
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hU : 0 < directFineResidualPrefactor cm Cm * (1 + 2 * (N : ℝ)) * Real.sqrt p.common.d1 := by
    have : 0 < Real.sqrt p.common.d1 := Real.sqrt_pos.2 hd1
    positivity
  have hpow : 0 < (26 / 25 : ℝ) ^ N := by positivity
  have hlog : Real.log (directFineResidualPrefactor cm Cm * (1 + 2 * (N : ℝ)) * Real.sqrt p.common.d1) ≤
      Real.log ((26 / 25 : ℝ) ^ N) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt hd1.le, Real.log_pow]
    have := p.common.directFine_residual_log_budget hc hcm hCm
    unfold directFineResidualRate at this
    linarith
  have hU' := (Real.log_le_log_iff hU hpow).mp hlog
  have hinv : (26 / 25 : ℝ) ^ N * (25 / 26 : ℝ) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  calc directFineResidualPrefactor cm Cm * (1 + 2 * (N : ℝ)) * Real.sqrt p.common.d1 * (25 / 26 : ℝ) ^ N
      ≤ (26 / 25 : ℝ) ^ N * (25 / 26 : ℝ) ^ N := mul_le_mul_of_nonneg_right hU' (by positivity)
    _ = 1 := hinv

/-- **Residual margin on a fine interval**: for every shortened step `0 < h ≤ h_f`,
`202 (1+2N) A h d₁^{3/2} (25/26)^N ≤ ε_h/4` (`N = J - 1`), the margin of the coarse chain. -/
theorem directFine_residual_budget {h : ℝ} (hh : h ≤ p.hF) :
    fineResidualBound cm Cm p.common.d1 h (p.common.J - 1) ≤ p.epsilon h / 4 := by
  set N := p.common.J - 1 with hNdef
  have hA := fineLocalMeanTimeConstant_pos hcm hCm
  have hd1 := p.common.d1_pos
  have hL := p.common.L2_pos
  have hL1 := p.common.one_lt_L2
  have hs : 0 < Real.sqrt p.common.d1 := Real.sqrt_pos.2 hd1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hq : 0 ≤ (25 / 26 : ℝ) ^ N := by positivity
  have hpow := p.directFine_residual_pow_budget hc hcm hCm
  have hpref : 808 * fineLocalMeanTimeConstant cm Cm ≤ directFineResidualPrefactor cm Cm := by
    unfold directFineResidualPrefactor; linarith
  have hW : 0 ≤ (1 + 2 * (N : ℝ)) * Real.sqrt p.common.d1 * (25 / 26 : ℝ) ^ N := by positivity
  -- h d₁ √d₁ ≤ √d₁ / 𝔏₂⁵
  have hhd : h * (p.common.d1 * Real.sqrt p.common.d1) ≤ Real.sqrt p.common.d1 / p.common.L2 ^ 5 := by
    calc h * (p.common.d1 * Real.sqrt p.common.d1) = (h * p.common.d1) * Real.sqrt p.common.d1 := by ring
      _ ≤ (p.hF * p.common.d1) * Real.sqrt p.common.d1 := by
          apply mul_le_mul_of_nonneg_right _ hs.le
          exact mul_le_mul_of_nonneg_right hh hd1.le
      _ = Real.sqrt p.common.d1 / p.common.L2 ^ 5 := by rw [p.hF_mul_d1]; ring
  have h1 : fineResidualBound cm Cm p.common.d1 h N ≤
      202 * (1 + 2 * (N : ℝ)) * fineLocalMeanTimeConstant cm Cm *
        (Real.sqrt p.common.d1 / p.common.L2 ^ 5) * (25 / 26 : ℝ) ^ N := by
    unfold fineResidualBound
    have e : 202 * (1 + 2 * (N : ℝ)) * fineLocalMeanTimeConstant cm Cm * h * (p.common.d1 * Real.sqrt p.common.d1) *
        (25 / 26 : ℝ) ^ N = (202 * (1 + 2 * (N : ℝ)) * fineLocalMeanTimeConstant cm Cm *
          (25 / 26 : ℝ) ^ N) * (h * (p.common.d1 * Real.sqrt p.common.d1)) := by ring
    rw [e]
    have e' : 202 * (1 + 2 * (N : ℝ)) * fineLocalMeanTimeConstant cm Cm *
        (Real.sqrt p.common.d1 / p.common.L2 ^ 5) * (25 / 26 : ℝ) ^ N =
        (202 * (1 + 2 * (N : ℝ)) * fineLocalMeanTimeConstant cm Cm * (25 / 26 : ℝ) ^ N) *
          (Real.sqrt p.common.d1 / p.common.L2 ^ 5) := by ring
    rw [e']
    exact mul_le_mul_of_nonneg_left hhd (by positivity)
  have h2 : 202 * (1 + 2 * (N : ℝ)) * fineLocalMeanTimeConstant cm Cm *
        (Real.sqrt p.common.d1 / p.common.L2 ^ 5) * (25 / 26 : ℝ) ^ N ≤ 1 / (4 * p.common.L2 ^ 5) := by
    have e : 202 * (1 + 2 * (N : ℝ)) * fineLocalMeanTimeConstant cm Cm *
        (Real.sqrt p.common.d1 / p.common.L2 ^ 5) * (25 / 26 : ℝ) ^ N =
        (202 * fineLocalMeanTimeConstant cm Cm *
          ((1 + 2 * (N : ℝ)) * Real.sqrt p.common.d1 * (25 / 26 : ℝ) ^ N)) / p.common.L2 ^ 5 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 808 * fineLocalMeanTimeConstant cm Cm *
        ((1 + 2 * (N : ℝ)) * Real.sqrt p.common.d1 * (25 / 26 : ℝ) ^ N) ≤ 1 := by
      calc _ ≤ directFineResidualPrefactor cm Cm *
            ((1 + 2 * (N : ℝ)) * Real.sqrt p.common.d1 * (25 / 26 : ℝ) ^ N) :=
            mul_le_mul_of_nonneg_right hpref hW
        _ = directFineResidualPrefactor cm Cm * (1 + 2 * (N : ℝ)) * Real.sqrt p.common.d1 *
            (25 / 26 : ℝ) ^ N := by ring
        _ ≤ 1 := hpow
    nlinarith [mul_le_mul_of_nonneg_right h3 (pow_pos hL 5).le]
  have h4 : 1 / (4 * p.common.L2 ^ 5) ≤ p.epsilon h / 4 := by
    have hlow := p.fine_epsilon_lower hh
    have h5 : 1 / p.common.L2 ^ 5 ≤ 1 / p.common.L2 :=
      one_div_le_one_div_of_le hL (le_self_pow₀ hL1.le (by norm_num))
    calc 1 / (4 * p.common.L2 ^ 5) = (1 / p.common.L2 ^ 5) / 4 := by field_simp
      _ ≤ (1 / p.common.L2) / 4 := by gcongr
      _ ≤ p.epsilon h / 4 := by gcongr
  exact h1.trans (h2.trans h4)

/-- **Derivative margin** (`C_Ω = 2`): `Λ · 2 A h d₁^{3/2} ≤ 𝔏₁² h_f d₂^{3/2}`, `Λ = 6 + 2 log N`. -/
theorem directFine_derivative_budget {h : ℝ} (hh : h ≤ p.hF) :
    fineDerivativeBound cm Cm p.common.d1 h (p.common.J - 1) ≤
      p.common.L1 ^ 2 * p.hF * (p.common.d2 * Real.sqrt p.common.d2) := by
  have hJ2 := p.common.two_le_J_of_scale
  have hA := fineLocalMeanTimeConstant_pos hcm hCm
  have hd1 := p.common.d1_pos
  have hL1 := p.common.one_lt_L1
  have hCL := p.common.directFine_CL1_le_L1
  have hJL := p.common.directFine_J_le
  have hhF := p.hF_pos
  have hd2 := p.common.d2_pos
  have hs : 0 < Real.sqrt p.common.d1 := Real.sqrt_pos.2 hd1
  have hs2 : 0 < Real.sqrt p.common.d2 := Real.sqrt_pos.2 hd2
  have hΛ : lebesgueLog (p.common.J - 1) ≤ 3 * (p.common.J : ℝ) := by
    have := lebesgueLog_le_three_mul_of_two_le (N := p.common.J - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hΛ0 := lebesgueLog_nonneg (p.common.J - 1)
  have hd12 := p.common.directFine_d1_le_d2
  have hsq : Real.sqrt p.common.d1 ≤ Real.sqrt p.common.d2 := Real.sqrt_le_sqrt hd12
  have hdd : p.common.d1 * Real.sqrt p.common.d1 ≤ p.common.d2 * Real.sqrt p.common.d2 :=
    mul_le_mul hd12 hsq hs.le p.common.d2_pos.le
  have hC0 : 0 ≤ p.common.constants.C0 + 1 := by linarith [p.common.constants.one_le_C0]
  have hAJ : 2 * fineLocalMeanTimeConstant cm Cm * lebesgueLog (p.common.J - 1) ≤ p.common.L1 ^ 2 := by
    calc 2 * fineLocalMeanTimeConstant cm Cm * lebesgueLog (p.common.J - 1)
        ≤ 2 * fineLocalMeanTimeConstant cm Cm * (3 * (p.common.J : ℝ)) := by gcongr
      _ = 6 * fineLocalMeanTimeConstant cm Cm * (p.common.J : ℝ) := by ring
      _ ≤ 6 * fineLocalMeanTimeConstant cm Cm * ((p.common.constants.C0 + 1) * p.common.L1) := by gcongr
      _ = (6 * fineLocalMeanTimeConstant cm Cm * (p.common.constants.C0 + 1)) * p.common.L1 := by ring
      _ ≤ p.common.constants.CL1 * p.common.L1 := mul_le_mul_of_nonneg_right hc.2.2.1 p.common.L1_pos.le
      _ ≤ p.common.L1 * p.common.L1 := mul_le_mul_of_nonneg_right hCL p.common.L1_pos.le
      _ = p.common.L1 ^ 2 := by ring
  unfold fineDerivativeBound
  calc lebesgueLog (p.common.J - 1) * (2 * fineLocalMeanTimeConstant cm Cm * h *
        (p.common.d1 * Real.sqrt p.common.d1))
      ≤ lebesgueLog (p.common.J - 1) * (2 * fineLocalMeanTimeConstant cm Cm * p.hF *
        (p.common.d2 * Real.sqrt p.common.d2)) := by gcongr
    _ = (2 * fineLocalMeanTimeConstant cm Cm * lebesgueLog (p.common.J - 1)) * p.hF *
        (p.common.d2 * Real.sqrt p.common.d2) := by ring
    _ ≤ p.common.L1 ^ 2 * p.hF * (p.common.d2 * Real.sqrt p.common.d2) := by gcongr

omit hc in
/-- **Covariance margin**: `D d₁ ≤ D L_h` on a fine interval, `L_h = p.tolerance h = d₂ ≥ d₁`. -/
theorem directFine_covariance_budget {h : ℝ} (hh : h ≤ p.hF) :
    fineLocalCovConstant cm Cm * p.common.d1 ≤ fineLocalCovConstant cm Cm * p.tolerance h := by
  rw [p.fine_tolerance_eq_d2 hh]
  have hD : 0 ≤ fineLocalCovConstant cm Cm := fineLocalCovConstant_nonneg hcm hCm
  exact mul_le_mul_of_nonneg_left p.common.directFine_d1_le_d2 hD

end ExactSchedule

end SqrtDiffusion.Parameters
