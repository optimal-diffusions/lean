import SqrtDiffusion.Parameters.DirApproxSchedScales

/-! # Precision facts for the guards of the second moment and mixed-time stages

Pure consequences of `eq:schedule` and the calibration, used to discharge `DirPropMomGuards` and
`DirPropMixedGuards` (`DirectApprox/DirApproxSchedGuards`):

* `Y_le`, `Y_small`: `K a_h 𝔏₁² 𝔡₂ ≤ θ/𝔏₂ ≤ θ_max` for every absolute coefficient `K ≤ K_l^{min}`;
* `sqrtaL_le`: `√a_h L_h ≤ √𝔡₂/256`;  `aL_sq_le`: `a_h L_h² ≤ L_h/𝔏₂⁵`;
* `a_lower`, `exp_neg_three_L1_le`: `a_h ≥ c_a/(𝔏₂⁴𝔡₂²) ≥ e^{-3𝔏₁}` (the floor `hfloor`);
* `exp_neg_L1_le_kappa`: `e^{-𝔏₁} ≤ κ/23` (`hE`);
* `dirApprox_rho_aux`: the retained-probe margin `T ≤ 10561 κ_p √p (√a L)`.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

theorem prec_pos (h : ℝ) : 0 < S.prec h := S.sched.precision_pos h
theorem tol_pos (h : ℝ) : 0 < S.tol h := S.sched.tolerance_pos h

theorem theta_le_max : S.A.θ ≤ dirApproxThetaMax S.X := S.bounds.θ_le

theorem L2_ge_one : 1 ≤ S.L2 := S.one_lt_L2.le

/-- `K a_h 𝔏₁² 𝔡₂ ≤ θ/𝔏₂` for every absolute coefficient `K ≤ K_l^{min}`. -/
theorem Y_le {h : ℝ} (hhi : h ≤ S.hC) {K : ℝ} (hK : K ≤ dirApproxKlMin S.X) :
    K * (S.prec h * S.L1 ^ 2 * S.d2) ≤ S.A.θ / S.L2 := by
  have hm := S.sched.retainedCal_loss_precision_L1_sq_d2 S.A S.retained hhi
  have hY0 : 0 ≤ S.prec h * S.L1 ^ 2 * S.d2 := by
    have := S.prec_pos h
    have := S.d2_pos
    positivity
  exact (S.absorb hK hY0).trans hm

theorem Y_small {h : ℝ} (hhi : h ≤ S.hC) {K : ℝ} (hK : K ≤ dirApproxKlMin S.X) :
    K * (S.prec h * S.L1 ^ 2 * S.d2) ≤ dirApproxThetaMax S.X := by
  refine (S.Y_le hhi hK).trans ?_
  have hθ := S.A.θ_pos
  have hL := S.L2_ge_one
  have : S.A.θ / S.L2 ≤ S.A.θ := by
    rw [div_le_iff₀ S.L2_pos]; nlinarith
  exact this.trans S.theta_le_max

theorem thetaMax_le_quarter : dirApproxThetaMax S.X ≤ 1 / 4 := by
  unfold dirApproxThetaMax
  exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

theorem thetaMax_le_sixtyfourth : dirApproxThetaMax S.X ≤ 1 / 64 := by
  unfold dirApproxThetaMax
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem thetaMax_le_thr : dirApproxThetaMax S.X ≤ dirApproxThr := by
  unfold dirApproxThetaMax
  exact min_le_left _ _

theorem thetaMax_le_thrMixed : dirApproxThetaMax S.X ≤ dirApproxThrMixed := by
  unfold dirApproxThetaMax
  exact (min_le_right _ _).trans (min_le_left _ _)

/-- `√a_h L_h ≤ √𝔡₂/256`. -/
theorem sqrtaL_le {h : ℝ} : Real.sqrt (S.prec h) * S.tol h ≤ Real.sqrt S.d2 / 256 := by
  have hsa : Real.sqrt (S.prec h) * S.tol h = S.E h / S.L2 :=
    S.sched.retainedCal_sqrt_precision_mul_tolerance h
  have hE := S.E_le (h := h)
  have hL16 := S.sixteen_le_L2
  have hL2 := S.L2_pos
  have hσ : Real.sqrt (S.tol h / S.L2) ≤ Real.sqrt S.d2 := by
    apply Real.sqrt_le_sqrt
    have h1 := S.sched.retainedCal_tolerance_le_d2 h
    rw [div_le_iff₀ hL2]
    have : S.tol h ≤ S.d2 := h1
    nlinarith [S.d2_pos]
  have h1 : S.E h ≤ Real.sqrt S.d2 / S.L2 :=
    hE.trans (div_le_div_of_nonneg_right hσ hL2.le)
  rw [hsa]
  calc S.E h / S.L2 ≤ Real.sqrt S.d2 / S.L2 / S.L2 := div_le_div_of_nonneg_right h1 hL2.le
    _ ≤ Real.sqrt S.d2 / 256 := by
        have hsd : 0 ≤ Real.sqrt S.d2 := Real.sqrt_nonneg _
        rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h256 : (256 : ℝ) ≤ S.L2 * S.L2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h256 hsd]

/-- `a_h L_h² ≤ L_h/𝔏₂⁵`. -/
theorem aL_sq_le {h : ℝ} : S.prec h * S.tol h ^ 2 ≤ S.tol h / S.L2 ^ 5 := by
  have hL2 := S.L2_pos
  have ht := S.tol_pos h
  have h1 := S.sched.retainedCal_precision_mul_tolerance_sq h
  have h2 := S.sched.retainedCal_E_sq h
  have hη := S.sched.retainedCal_eta_le_inv_L2
  have hη0 := S.sched.eta_pos
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  show S.sched.precision h * S.sched.tolerance h ^ 2 ≤ S.sched.tolerance h / S.sched.common.L2 ^ 5
  rw [h1, h2]
  have h3 : S.c.ca * S.sched.eta ≤ 1 / S.sched.common.L2 := by
    calc S.c.ca * S.sched.eta ≤ 1 * S.sched.eta := mul_le_mul_of_nonneg_right (by linarith) hη0.le
      _ ≤ 1 / S.sched.common.L2 := by linarith
  have h4 : S.c.ca * S.sched.eta * S.sched.tolerance h ≤ S.sched.tolerance h / S.sched.common.L2 := by
    calc _ ≤ 1 / S.sched.common.L2 * S.sched.tolerance h := mul_le_mul_of_nonneg_right h3 ht.le
      _ = _ := by ring
  have e1 : S.c.ca * S.sched.eta * S.sched.tolerance h / S.sched.common.L2 ^ 2 / S.sched.common.L2 ^ 2 ≤
      S.sched.tolerance h / S.sched.common.L2 / S.sched.common.L2 ^ 2 / S.sched.common.L2 ^ 2 :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h4 (by positivity)) (by positivity)
  refine e1.trans (le_of_eq ?_)
  field_simp

/-- `a_h ≥ c_a/(𝔏₂⁴ 𝔡₂²)`. -/
theorem a_lower (h : ℝ) : S.c.ca / (S.L2 ^ 4 * S.d2 ^ 2) ≤ S.prec h := by
  have hL2 := S.L2_pos
  have hd := S.d2_pos
  have hn := S.sched.retainedCal_one_le_n0_add_L1
  have hF := S.sched.hF_pos
  have hbh : S.sched.hF ≤ S.sched.barH h := le_max_right _ _
  show S.c.ca / (S.sched.common.L2 ^ 4 * S.sched.common.d2 ^ 2) ≤ S.sched.precision h
  unfold ReferenceSchedule.precision
  have hη : 1 / S.sched.common.d2 ≤ S.sched.eta := by
    unfold ReferenceSchedule.eta
    exact div_le_div_of_nonneg_right hn hd.le
  have hhF : S.sched.hF = 1 / (S.sched.common.L2 ^ 4 * S.sched.common.d2) := rfl
  have hca := S.c.ca_pos
  calc S.c.ca / (S.sched.common.L2 ^ 4 * S.sched.common.d2 ^ 2)
      = S.c.ca * (1 / S.sched.common.d2) * (1 / (S.sched.common.L2 ^ 4 * S.sched.common.d2)) := by
        field_simp
    _ ≤ S.c.ca * S.sched.eta * S.sched.barH h := by
        rw [← hhF]
        have h1 : S.c.ca * (1 / S.sched.common.d2) ≤ S.c.ca * S.sched.eta :=
          mul_le_mul_of_nonneg_left hη hca.le
        exact mul_le_mul h1 hbh hF.le (mul_nonneg hca.le S.sched.eta_pos.le)

theorem extra_L1 {x : ℝ} (hx : x ≤ S.c.CL1) : x ≤ S.L1 := hx.trans S.CL1_le_L1

theorem CL1_ge_sixteen : 16 ≤ S.c.CL1 := by
  have h := S.extra.2.1
  have h2 : (1 : ℝ) ≤ S.c.CL2 := by exact_mod_cast S.c.one_le_CL2
  nlinarith

/-- `e^{-3 𝔏₁} ≤ c_a/(𝔏₂⁴ 𝔡₂²)` (`hfloor`). -/
theorem exp_neg_three_L1_le : Real.exp (-(3 * S.L1)) ≤ S.c.ca / (S.L2 ^ 4 * S.d2 ^ 2) := by
  have hL1 := S.one_lt_L1
  have hL2 := S.L2_pos
  have hd := S.d2_pos
  have hca := S.c.ca_pos
  have hx : 1 ≤ S.L1 := hL1.le
  have hCL2 : (0 : ℝ) ≤ S.c.CL2 := Nat.cast_nonneg _
  have hA : (2 + Real.log (1 / S.c.ca)) ≤ S.L1 := S.extra_L1 S.extra.2.2.2.1
  have hB : (4 * (6 * (S.c.CL2 : ℝ) + 2) / 2) ^ 2 ≤ S.L1 := by
    have e : (4 * (6 * (S.c.CL2 : ℝ) + 2) / 2) ^ 2 = (12 * (S.c.CL2 : ℝ) + 4) ^ 2 := by ring
    rw [e]
    exact S.extra_L1 S.extra.2.1
  have hbud := retainedCal_log_budget (A := 2 + Real.log (1 / S.c.ca)) (B := 6 * (S.c.CL2 : ℝ) + 2)
    (θ := 2) (x := S.L1) (by positivity) (by norm_num) hx (by linarith) hB
  have hlogd := S.sched.common.retainedCal_log_d2_le
  have hL0 : S.sched.common.L0 = S.L1 / S.c.CL1 := S.sched.common.retainedCal_L0_eq
  have hCL1 := S.CL1_ge_sixteen
  have hL0le : S.sched.common.L0 ≤ S.L1 / 16 := by
    rw [hL0]
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hCL1
  have hlogL2 : Real.log S.L2 = (S.c.CL2 : ℝ) * Real.log S.L1 := S.sched.common.retainedCal_log_L2
  have hlogLam : Real.log (S.L2 ^ 4 * S.d2 ^ 2 / S.c.ca) ≤ 3 * S.L1 := by
    rw [Real.log_div (by positivity) hca.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hlogL2]
    have hlc : Real.log (1 / S.c.ca) = -Real.log S.c.ca := by
      rw [one_div, Real.log_inv]
    have hlog1 : (0 : ℝ) ≤ Real.log S.L1 := Real.log_nonneg hx
    have h2 : (2 : ℝ) * Real.log S.d2 ≤ 2 * (S.sched.common.L0 + 1 +
        ((S.sched.common.constants.CL2 : ℝ) + 1) * Real.log S.sched.common.L1) := by linarith
    have hCL : (S.sched.common.constants.CL2 : ℝ) = (S.c.CL2 : ℝ) := rfl
    rw [hCL] at h2
    push_cast
    nlinarith
  have hpos : 0 < S.L2 ^ 4 * S.d2 ^ 2 / S.c.ca := by positivity
  calc Real.exp (-(3 * S.L1)) ≤ Real.exp (-Real.log (S.L2 ^ 4 * S.d2 ^ 2 / S.c.ca)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = S.c.ca / (S.L2 ^ 4 * S.d2 ^ 2) := by
        rw [Real.exp_neg, Real.exp_log hpos, inv_div]

/-- `e^{-𝔏₁} ≤ κ/23` (`hE`). -/
theorem exp_neg_L1_le_kappa : Real.exp (-S.L1) ≤ S.X.κ / 23 := by
  have h1 : Real.log (23 / S.X.κ) ≤ S.L1 := S.extra_L1 S.extra.2.2.2.2
  have hκ := S.X.κ_pos
  calc Real.exp (-S.L1) ≤ Real.exp (-Real.log (23 / S.X.κ)) := Real.exp_le_exp.2 (by linarith)
    _ = S.X.κ / 23 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

end DirApproxSchedData

/-- The retained-probe margin in pure real variables. -/
theorem dirApprox_rho_aux {a p L κp κ cC R : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p) (hL : 1 ≤ L) (hκp : 1 ≤ κp)
    (hκ : κ ≤ 1) (hcC : cC ≤ 1) :
    Tests.approxMomProbeOffset a p (1 / 32) R cC L κp + Tests.approxMomProbeSlope a p (1 / 32) κp * (9 * (κ * L)) ≤
      10561 * κp * Real.sqrt p * (Real.sqrt a * L) := by
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hq0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hq1 : 1 ≤ Real.sqrt p := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hp
  have hsl : Tests.approxMomProbeSlope a p (1 / 32) κp = 1056 * κp * (Real.sqrt a * Real.sqrt p) := by
    unfold Tests.approxMomProbeSlope
    rw [Real.sqrt_mul ha]
    norm_num
    ring
  have hexp : Real.exp (-(1 / 32) * R ^ 2 / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ R ^ 2 := by positivity
    nlinarith
  have hu : 0 ≤ Real.sqrt a * L := by positivity
  have hκpp : 0 ≤ 1056 * κp := by linarith
  have hs0 : 0 ≤ Real.sqrt a * Real.sqrt p := by positivity
  unfold Tests.approxMomProbeOffset
  rw [hsl]
  have t1 : 1056 * κp * (Real.sqrt a * Real.sqrt p) * Real.exp (-(1 / 32) * R ^ 2 / 8) ≤
      1056 * κp * (Real.sqrt a * Real.sqrt p) := by
    have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hκpp hs0)
    linarith
  have h1 : Real.sqrt a * Real.sqrt p ≤ Real.sqrt p * (Real.sqrt a * L) := by
    calc Real.sqrt a * Real.sqrt p = Real.sqrt p * Real.sqrt a := by ring
      _ ≤ Real.sqrt p * (Real.sqrt a * L) := mul_le_mul_of_nonneg_left (by nlinarith) hq0
  have t2 : 1056 * κp * (Real.sqrt a * Real.sqrt p) * (9 * (κ * L)) ≤
      1056 * κp * (9 * (Real.sqrt p * (Real.sqrt a * L))) := by
    have h3 : Real.sqrt a * Real.sqrt p * (9 * (κ * L)) = (9 * κ * Real.sqrt p) * (Real.sqrt a * L) := by ring
    have h4 : (9 * κ * Real.sqrt p) * (Real.sqrt a * L) ≤ 9 * (Real.sqrt p * (Real.sqrt a * L)) := by
      have : 9 * κ * Real.sqrt p ≤ 9 * Real.sqrt p := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this hu]
    have := mul_le_mul_of_nonneg_left (h3.le.trans h4) hκpp
    linarith
  have t3 : cC * Real.sqrt a * L ≤ 1 * (Real.sqrt a * L) := by nlinarith
  have t1' : 1056 * κp * (Real.sqrt a * Real.sqrt p) ≤ 1056 * κp * (Real.sqrt p * (Real.sqrt a * L)) :=
    mul_le_mul_of_nonneg_left h1 hκpp
  have t4 : Real.sqrt a * L ≤ κp * Real.sqrt p * (Real.sqrt a * L) := by
    have : 1 ≤ κp * Real.sqrt p := by nlinarith
    nlinarith
  nlinarith

end SqrtDiffusion.Parameters
