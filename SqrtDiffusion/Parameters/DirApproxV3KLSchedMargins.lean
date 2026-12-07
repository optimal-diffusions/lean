import SqrtDiffusion.Parameters.DirApproxSchedPrecision
import SqrtDiffusion.Parameters.DirApproxSchedResidual
import SqrtDiffusion.Parameters.DirectCoarseResidualBudget
import SqrtDiffusion.Tests.ApproxMoment.KLScore
import SqrtDiffusion.Posterior.DyadicKLEulerMoments

/-! # Calibration of the forward KL program under `eq:schedule` (`main_upper_v3`)

Manuscript (`main_upper_v3_sections`, `f52185f`): `appendix_parameters.tex` (`eq:forward-kl-parameter-margin`:
`h L_h + h² 𝔡₂ + 2^{-J} h 𝔡₁ ≪ 𝔏₂⁻¹`; `a_h 𝔡₂ ≤ 𝔏₂⁻⁵`), `lem:forward-kl-test`, `lem:dyadic-kl-certificate`,
`lem:kl-euler-moments`.  Plan, hypothesis tables, constants: `docs/implementation/T5-v3-kl-fail-sched.md` (sections 2-3).

For `S : DirApproxSchedData` and a coarse interval `h_f ≤ h ≤ h_c` (so `h̄ = h`), this file derives from the reference
schedule the numerical hypotheses of the forward KL pieces (`Tests/ApproxMoment/KL*`, `Posterior/DyadicKL*`):

* `forwardKL_parameter_margin`: `h L_h + h² 𝔡₂ + 2^{-J} h 𝔡₁ ≤ 3 𝔏₂⁻⁴` (`d1_le_two_pow`: `𝔡₁ ≤ 2^J`);
* `klBudget_le`, `klBudget_chebyshev`: the replica budget of `lem:forward-kl-test` is at most `2·10⁶ κ_m 𝔏₂⁻⁴`, hence
  `8·budget² ≤ (ϑ/𝔏₂)²` once `1 ≤ ϑ 𝔏₁` (`DirApproxV3KLFraction`: the only new lower bound on `C_{𝔏₁}`);
* `klPrecision_ok`: `a_j · 2² · D ≤ thr` at every quadrature point (`a_j = v_j² a_h ≤ 4a_h`, `D = 12 𝔡₂`);
* `klExactStatistic_close_sched`: `lem:forward-kl-test` for the exact-score median with all parameter hypotheses discharged;
* `three_h_le_tauStar`, `dyadic_kl_certificate_sched`: the hypotheses `3h ≤ τ_*(κ)`, `1 ≤ J` of `dyadic_kl_certificate_exp` and the
  additive errors `≤ K_d 𝔏₂⁻⁷`;
* `klEuler_smallness`, `klEuler_moments_sched`: the smallness conditions `γ̄ ≤ c/2`, `γ̄ C K₀' ≤ c/4` of `kl_euler_moments`;
* `klSound_margin`, `klComplete_margin`: the arithmetic of the soundness and Jeffreys-free completeness margins;
* `klMargins`: a bundle `DirApproxV3KLMargins` of the numerical hypotheses.

Constants: `c₀ = 1/32`, `C₀ = 1`, rate `1`, `D = 12 𝔡₂`, `p = 2`, `L = 12 L_h` (those of `schedMixedConsts`).
-/

noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior
namespace DirApproxSchedData
variable (S : DirApproxSchedData)

theorem barH_eq_of_hF_le {h : ℝ} (hlo : S.hF ≤ h) : S.sched.barH h = h := max_eq_left hlo

/-- `h L_h = 𝔏₂⁻⁴` on a coarse interval. -/
theorem step_mul_tol {h : ℝ} (hlo : S.hF ≤ h) : h * S.tol h = 1 / S.L2 ^ 4 := by
  have := S.sched.retainedCal_barH_mul_tolerance h
  rwa [S.barH_eq_of_hF_le hlo] at this

theorem step_le_inv_L2_pow_seven {h : ℝ} (hhi : h ≤ S.hC) : h ≤ 1 / S.L2 ^ 7 :=
  hhi.trans S.sched.retainedCal_hC_le_inv_L2_pow

theorem L0_le_L1_div_sixteen : S.sched.common.L0 ≤ S.L1 / 16 := by
  have hL0 : S.sched.common.L0 = S.L1 / S.c.CL1 := S.sched.common.retainedCal_L0_eq
  have hCL1 := S.CL1_ge_sixteen
  rw [hL0]
  exact div_le_div_of_nonneg_left (by linarith [S.L1_pos]) (by norm_num) hCL1

/-- `d₁ ≤ 2^J` (`J ≥ C₀ 𝔏₁ ≥ 𝔏₁`, `log d₁ ≤ 𝔏₀ + log 2 + log 𝔏₁`, `𝔏₀ ≤ 𝔏₁/16`, `𝔏₁ ≥ 104`). -/
theorem d1_le_two_pow : S.d1 ≤ 2 ^ S.J := by
  have hL1 := S.L1_ge
  have hd1 := S.sched.common.directResidual_log_d1_le
  have hL0 := S.L0_le_L1_div_sixteen
  have hlog := Real.log_le_sub_one_of_pos (show 0 < S.L1 / 8 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  have h8 : Real.log 8 ≤ 3 := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hJ : S.c.C0 * S.L1 ≤ (S.J : ℝ) := Nat.le_ceil _
  have hC0 := S.c.one_le_C0
  have hJL : S.L1 ≤ (S.J : ℝ) := by nlinarith
  have hlogd : Real.log S.d1 ≤ (S.J : ℝ) * Real.log 2 := by
    have hlogL1 : Real.log S.L1 ≤ S.L1 / 8 + 2 := by linarith
    have : (S.J : ℝ) * Real.log 2 ≥ S.L1 * 0.69 := by nlinarith
    show Real.log S.sched.common.d1 ≤ _
    nlinarith
  calc S.d1 = Real.exp (Real.log S.d1) := (Real.exp_log S.d1_pos).symm
    _ ≤ Real.exp ((S.J : ℝ) * Real.log 2) := Real.exp_le_exp.2 hlogd
    _ = 2 ^ S.J := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]


/-- **`eq:forward-kl-parameter-margin`**: `h L_h + h² d₂ + 2^{-J} h d₁ ≤ 3 𝔏₂⁻⁴` on a coarse interval. -/
theorem forwardKL_parameter_margin {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    h * S.tol h + h ^ 2 * S.d2 + (1 / 2 : ℝ) ^ S.J * h * S.d1 ≤ 3 / S.L2 ^ 4 := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hL2 := S.L2_pos
  have hL2one := S.L2_ge_one
  have h1 := S.step_mul_tol hlo
  have h2 := S.sched.retainedCal_h_sq_mul_d2_le hh.le hhi
  have h3 := S.step_le_inv_L2_pow_seven hhi
  have hp4 : 0 < S.L2 ^ 4 := by positivity
  have h134 : 1 / S.L2 ^ 13 ≤ 1 / S.L2 ^ 4 :=
    one_div_le_one_div_of_le hp4 (pow_le_pow_right₀ hL2one (by norm_num))
  have h74 : 1 / S.L2 ^ 7 ≤ 1 / S.L2 ^ 4 :=
    one_div_le_one_div_of_le hp4 (pow_le_pow_right₀ hL2one (by norm_num))
  have hd := S.d1_le_two_pow
  have hhalf : (1 / 2 : ℝ) ^ S.J * S.d1 ≤ 1 := by
    calc (1 / 2 : ℝ) ^ S.J * S.d1 ≤ (1 / 2 : ℝ) ^ S.J * 2 ^ S.J :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have h4 : (1 / 2 : ℝ) ^ S.J * h * S.d1 ≤ h := by
    calc (1 / 2 : ℝ) ^ S.J * h * S.d1 = h * ((1 / 2 : ℝ) ^ S.J * S.d1) := by ring
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left hhalf hh.le
      _ = h := mul_one h
  have : 3 / S.L2 ^ 4 = 1 / S.L2 ^ 4 + 1 / S.L2 ^ 4 + 1 / S.L2 ^ 4 := by ring
  rw [this]
  linarith

/-! ### The replica budget of `lem:forward-kl-test` under `eq:schedule` -/

/-- The replica budget `approxKLReplicaBudget` of the forward KL test with the constants of the schedule
(`c₀ = 1/32`, `C₀ = 1`, rate `1`, `D = 12 d₂`, `p = 2`, `L = 12 L_h`). -/
def klBudget (h : ℝ) : ℝ :=
  Tests.approxKLReplicaBudget (Real.exp (3 * h)) (S.prec h) S.J (1 / 32) 1 1 (12 * S.d2) 2 (12 * S.tol h)

theorem prec_le_inv_L2_pow_five {h : ℝ} (hhi : h ≤ S.hC) : S.prec h * S.d2 ≤ 1 / S.L2 ^ 5 :=
  S.sched.retainedCal_precision_mul_d2_le hhi

/-- The node budget is at most `(8064 κ_m + 1024) L + 4` (`L = 12 L_h`, `κ_m` the mixed conditioning coefficient). -/
theorem klNodeBudget_le {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (j : Fin (S.J + 2)) :
    Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J (1 / 32) 1 1 (12 * S.d2) 2 (12 * S.tol h) j ≤
      (8064 * dirApproxCoefMixed + 1024) * (12 * S.tol h) + 4 := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hap := S.prec_pos h
  have hd := S.d2_pos
  have hd1 : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  have hL16 := S.sixteen_le_L2
  have hL5 : (16 : ℝ) ^ 5 ≤ S.L2 ^ 5 := pow_le_pow_left₀ (by norm_num) hL16 5
  have hpd := S.prec_le_inv_L2_pow_five hhi
  have hpd' : S.prec h * S.d2 ≤ 1 / 16 ^ 5 := by
    refine hpd.trans ?_
    exact one_div_le_one_div_of_le (by norm_num) hL5
  have hah : S.prec h ≤ 1 / 16 ^ 5 := by nlinarith
  have hj1 := Tests.one_le_approxKLScale hv1 S.J j
  have hj2 := (Tests.approxKLScale_le hv1 S.J j).trans hv2
  have hpa := Tests.approxKLPrecision_ge hv1 hap.le S.J j
  have hpb := Tests.approxKLPrecision_le hv1 hv2 hap.le S.J j
  set a := Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j with ha
  have ha0 : 0 < a := lt_of_lt_of_le hap hpa
  have ha1 : a ≤ 1 := by nlinarith
  have hprec : a * 2 ^ 2 * (12 * S.d2) ≤ 1 := by nlinarith
  have hκ := one_le_dirApproxCoefMixed
  have hrad := Posterior.conditioningFineRadiusSq_precision_le (C := dirApproxCoefMixed) (D := 12 * S.d2)
    (p := 2) (a := a) (ε := 1) (by linarith) (by linarith) le_rfl ha0 ha1 hprec
  have hradsq : Tests.mixedTimeRadius (1 / 32) 1 1 (12 * S.d2) 2 a ^ 2 =
      Posterior.conditioningFineRadiusSq dirApproxCoefMixed (12 * S.d2) 2 a := by
    unfold Tests.mixedTimeRadius Posterior.conditioningChosenRadius
    exact Real.sq_sqrt (Posterior.conditioningFineRadiusSq_nonneg (C := dirApproxCoefMixed) (by linarith) (by linarith) (by norm_num) ha0 ha1)
  have htol1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
  have hL0 : 0 ≤ 12 * S.tol h := by linarith
  have hsq : Real.sqrt a ≤ 1 := by
    rw [Real.sqrt_le_one]; exact ha1
  have hexp : Real.exp (-1 * 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have hexp0 := Real.exp_pos (-1 * 2)
  have hsqn := Real.sqrt_nonneg a
  have hradbound : a * 2 * Posterior.conditioningFineRadiusSq dirApproxCoefMixed (12 * S.d2) 2 a ≤
      dirApproxCoefMixed * (3 * 1 / 2 + 2 * Real.sqrt 1) := hrad
  rw [Real.sqrt_one] at hradbound
  unfold Tests.approxKLNodeBudget Tests.mixedTimeEvenBudget Tests.mixedTimeOddBudget
  rw [← ha]
  rw [hradsq]
  have e1 : 2304 * a * 2 * Posterior.conditioningFineRadiusSq dirApproxCoefMixed (12 * S.d2) 2 a * (12 * S.tol h) =
      2304 * (a * 2 * Posterior.conditioningFineRadiusSq dirApproxCoefMixed (12 * S.d2) 2 a) * (12 * S.tol h) := by
    ring
  have hE : 2304 * a * 2 * Posterior.conditioningFineRadiusSq dirApproxCoefMixed (12 * S.d2) 2 a *
      (12 * S.tol h) ≤ 8064 * dirApproxCoefMixed * (12 * S.tol h) := by
    rw [e1]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hradbound (by norm_num : (0 : ℝ) ≤ 2304)) hL0
    nlinarith
  have hO : Tests.approxKLScale (Real.exp (3 * h)) S.J j * (256 * 2 * (12 * S.tol h) + Real.exp (-1 * 2)) ≤
      2 * (512 * (12 * S.tol h) + 1) := by
    have h1 : 256 * 2 * (12 * S.tol h) + Real.exp (-1 * 2) ≤ 512 * (12 * S.tol h) + 1 := by nlinarith
    calc _ ≤ 2 * (256 * 2 * (12 * S.tol h) + Real.exp (-1 * 2)) :=
          mul_le_mul hj2 le_rfl (by positivity) (by norm_num)
      _ ≤ _ := by nlinarith
  nlinarith


/-- **The replica budget of `lem:forward-kl-test` is `O(𝔏₂⁻⁴)`**: `budget ≤ 2·10⁶ κ_m 𝔏₂⁻⁴` on a coarse interval
(`h L_h = 𝔏₂⁻⁴`, `h² d₂ ≤ 𝔏₂⁻¹³`, `a_h d₂ ≤ 𝔏₂⁻⁵`; the manuscript's `≲ h L + h² d₂`). -/
theorem klBudget_le {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    S.klBudget h ≤ 2 * 10 ^ 6 * dirApproxCoefMixed * (1 / S.L2 ^ 4) := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ :=
    Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hκ := one_le_dirApproxCoefMixed
  have hu := S.step_mul_tol hlo
  have hL2one := S.L2_ge_one
  have hL2 := S.L2_pos
  have hp4 : 0 < S.L2 ^ 4 := by positivity
  have hu1 : 1 / S.L2 ^ 4 ≤ 1 := by
    rw [div_le_one hp4]; exact one_le_pow₀ hL2one
  have hu0 : 0 < 1 / S.L2 ^ 4 := by positivity
  have hhu : h ≤ 1 / S.L2 ^ 4 := by
    refine (S.step_le_inv_L2_pow_seven hhi).trans ?_
    exact one_div_le_one_div_of_le hp4 (pow_le_pow_right₀ hL2one (by norm_num))
  have hh2d : h ^ 2 * S.d2 ≤ 1 / S.L2 ^ 4 := by
    refine (S.sched.retainedCal_h_sq_mul_d2_le hh.le hhi).trans ?_
    exact one_div_le_one_div_of_le hp4 (pow_le_pow_right₀ hL2one (by norm_num))
  have htol1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
  have hd1 : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  set Bb := (8064 * dirApproxCoefMixed + 1024) * (12 * S.tol h) + 4 with hBb
  have hBb0 : 0 ≤ Bb := by rw [hBb]; positivity
  have hnode := fun j => S.klNodeBudget_le hlo hhi j
  have hnn : ∀ j : Fin (S.J + 2), 0 ≤ Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J (1 / 32) 1 1
      (12 * S.d2) 2 (12 * S.tol h) j := fun j =>
    Tests.approxKLNodeBudget_nonneg (Real.exp (3 * h)) (S.prec h) hv1 S.J (1 / 32) 1 1 (12 * S.d2) 2
      (12 * S.tol h) (by linarith) (by norm_num) (S.prec_pos h).le j
  have hw0 := Tests.approxKLWeight_nonneg S.J
  have hwsum := Tests.approxKLWeight_sum_fin S.J
  have hsum : ∑ j : Fin (S.J + 2), Tests.approxKLWeight S.J j *
      Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J (1 / 32) 1 1 (12 * S.d2) 2 (12 * S.tol h) j ≤ Bb := by
    calc _ ≤ ∑ j : Fin (S.J + 2), Tests.approxKLWeight S.J j * Bb :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hnode j) (hw0 j)
      _ = Bb := by rw [← Finset.sum_mul, hwsum, one_mul]
  have hn0 := hnode 0
  unfold klBudget Tests.approxKLReplicaBudget
  have htb : Tests.mixedTimeTraceBudget (1 / 32) 1 (12 * S.d2) = 3168 * S.d2 := by
    unfold Tests.mixedTimeTraceBudget; ring
  rw [htb]
  have hv0 : 0 ≤ Real.exp (3 * h) - 1 := by linarith
  have p1 : (Real.exp (3 * h) - 1) * (∑ j : Fin (S.J + 2), Tests.approxKLWeight S.J j *
      Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J (1 / 32) 1 1 (12 * S.d2) 2 (12 * S.tol h) j +
      Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J (1 / 32) 1 1 (12 * S.d2) 2 (12 * S.tol h) 0) ≤
      (6 * h) * (2 * Bb) := by
    refine mul_le_mul hv3 (by linarith) ?_ (by linarith)
    have hs0 : 0 ≤ ∑ j : Fin (S.J + 2), Tests.approxKLWeight S.J j *
      Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J (1 / 32) 1 1 (12 * S.d2) 2 (12 * S.tol h) j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (hnn j)
    have h00 := hnn 0
    linarith
  have p2 : (Real.exp (3 * h) - 1) ^ 2 * (3168 * S.d2) ≤ 36 * h ^ 2 * (3168 * S.d2) :=
    mul_le_mul_of_nonneg_right hv4 (by positivity)
  have p3 : (Real.exp (3 * h) ^ 2 - 1) / 2 * (12 * S.tol h) ≤ 9 * h * (12 * S.tol h) := by
    have : (Real.exp (3 * h) ^ 2 - 1) / 2 ≤ 9 * h := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have e1 : (6 * h) * (2 * Bb) = 12 * ((8064 * dirApproxCoefMixed + 1024) * 12 * (h * S.tol h) + 4 * h) := by
    rw [hBb]; ring
  have e3 : 9 * h * (12 * S.tol h) = 108 * (h * S.tol h) := by ring
  rw [hu] at e1 e3
  have e2 : 36 * h ^ 2 * (3168 * S.d2) = 114048 * (h ^ 2 * S.d2) := by ring
  have hfinal : 12 * ((8064 * dirApproxCoefMixed + 1024) * 12 * (1 / S.L2 ^ 4) + 4 * h) +
      114048 * (h ^ 2 * S.d2) + 108 * (1 / S.L2 ^ 4) ≤ 2 * 10 ^ 6 * dirApproxCoefMixed * (1 / S.L2 ^ 4) := by
    nlinarith
  linarith


/-! ### The Chebyshev margin `8·budget² ≤ δ²`, `δ = ϑ/𝔏₂` -/

end DirApproxSchedData

/-- The fraction `ϑ` of `lem:forward-kl-test` (a sufficiently small absolute constant, fixed with the test constants before
`C_{𝔏₂}`, `C_{𝔏₁}`).  The only compatibility with the schedule is the monotone lower bound `1 ≤ ϑ 𝔏₁` on `C_{𝔏₁}`. -/
structure DirApproxV3KLFraction (S : DirApproxSchedData) (ϑ : ℝ) : Prop where
  pos : 0 < ϑ
  one_le : 1 ≤ ϑ * S.L1

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

theorem coefMixed_le_L1_div : 2 * 10 ^ 6 * dirApproxCoefMixed ≤ S.L1 := by
  refine S.K_le_L1 (le_dirApproxKlMin ?_)
  have h1 := (dirApproxM_ge S.X).2.2.2.2.2.1
  have h2 := (dirApproxM_ge S.X).1
  norm_num
  linarith

/-- **The Chebyshev margin of `lem:forward-kl-test` for `δ = ϑ/𝔏₂`** (hypothesis `hB` of
`approxKLExactStatistic_close_except`): `8 · budget² ≤ (ϑ/𝔏₂)²`. -/
theorem klBudget_chebyshev {h ϑ : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (hϑ : DirApproxV3KLFraction S ϑ) :
    8 * (S.klBudget h) ^ 2 ≤ (ϑ / S.L2) ^ 2 := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hB0 : 0 ≤ S.klBudget h :=
    Tests.approxKLReplicaBudget_nonneg _ _ hv1 _ _ _ _ _ _ _ (by norm_num) (by
      have := S.sched.common.one_lt_d2; show (1 : ℝ) ≤ 12 * S.d2; have := S.d2_pos
      have : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
      linarith) (by
      have : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
      show (1 : ℝ) ≤ 1 * (12 * S.d2); linarith) (by
      have := S.sched.retainedCal_one_le_tolerance hhi; show (1 : ℝ) ≤ 12 * S.tol h; linarith)
      (by norm_num) (S.prec_pos h).le
  have hbud := S.klBudget_le hlo hhi
  have hK := S.coefMixed_le_L1_div
  have hL2 := S.L2_pos
  have hL1 := S.L1_ge
  have hp4 : 0 < S.L2 ^ 4 := by positivity
  have hu0 : 0 < 1 / S.L2 ^ 4 := by positivity
  have hB1 : S.klBudget h ≤ S.L1 * (1 / S.L2 ^ 4) :=
    hbud.trans (mul_le_mul_of_nonneg_right hK hu0.le)
  have hsq : (S.klBudget h) ^ 2 ≤ (S.L1 * (1 / S.L2 ^ 4)) ^ 2 := pow_le_pow_left₀ hB0 hB1 2
  have h8 := S.L1_pow_eight_le_L2
  have hL16 := S.sixteen_le_L2
  have hL14 : S.L1 ^ 4 ≤ S.L1 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- `8 L₁² ≤ ϑ² 𝔏₂⁶` from `ϑ 𝔏₁ ≥ 1` and `8 L₁⁴ ≤ 𝔏₂`
  have hϑ2 : 1 ≤ (ϑ * S.L1) ^ 2 := by nlinarith [hϑ.one_le]
  have hkey : 8 * S.L1 ^ 4 ≤ S.L2 ^ 6 := by
    have h5 : (8 : ℝ) ≤ S.L2 ^ 5 := by
      have : (16 : ℝ) ^ 5 ≤ S.L2 ^ 5 := pow_le_pow_left₀ (by norm_num) hL16 5
      nlinarith
    calc 8 * S.L1 ^ 4 ≤ S.L2 ^ 5 * S.L2 := by nlinarith
      _ = S.L2 ^ 6 := by ring
  have hfin : 8 * (S.L1 * (1 / S.L2 ^ 4)) ^ 2 ≤ (ϑ / S.L2) ^ 2 := by
    have e1 : 8 * (S.L1 * (1 / S.L2 ^ 4)) ^ 2 = 8 * S.L1 ^ 2 / S.L2 ^ 8 := by field_simp
    have e2 : (ϑ / S.L2) ^ 2 = ϑ ^ 2 / S.L2 ^ 2 := by rw [div_pow]
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hL1sq : 0 < S.L1 ^ 2 := by positivity
    -- 8 L₁² L₂² ≤ ϑ² L₂⁸ ⟸ 8 L₁⁴ ≤ L₂⁶ and 1 ≤ ϑ² L₁²
    have : 8 * S.L1 ^ 2 * S.L2 ^ 2 * S.L1 ^ 2 ≤ ϑ ^ 2 * S.L1 ^ 2 * S.L2 ^ 8 := by
      have h6 : 8 * S.L1 ^ 4 * S.L2 ^ 2 ≤ S.L2 ^ 6 * S.L2 ^ 2 :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
      have h7 : S.L2 ^ 8 ≤ (ϑ * S.L1) ^ 2 * S.L2 ^ 8 := by nlinarith [pow_pos hL2 8]
      nlinarith
    nlinarith
  calc 8 * (S.klBudget h) ^ 2 ≤ 8 * (S.L1 * (1 / S.L2 ^ 4)) ^ 2 := by linarith
    _ ≤ _ := hfin


/-! ### The precision conditions and the exact-score median -/

/-- **The precision condition of `lem:forward-kl-test` at every quadrature point**: `a_j · 2² · D ≤ thr(c₀/2, coef)` with
`a_j = v_j² a_h ≤ 4 a_h`, `D = 12 d₂`. -/
theorem klPrecision_ok {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (j : Fin (S.J + 2)) :
    Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j * 2 ^ 2 * (12 * S.d2) ≤ dirApproxThrMixed := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hap := S.prec_pos h
  have hd := S.d2_pos
  have hL1 := S.L1_ge
  have hpb := Tests.approxKLPrecision_le hv1 hv2 hap.le S.J j
  have hY := S.Y_small hhi (K := 12) (le_dirApproxKlMin (by
    have := (dirApproxM_ge S.X).1; nlinarith))
  have hthr := S.thetaMax_le_thrMixed
  have hL1sq : (16 : ℝ) ≤ S.L1 ^ 2 := by nlinarith
  have h1 : 0 ≤ S.prec h * S.d2 := by positivity
  calc Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j * 2 ^ 2 * (12 * S.d2)
      ≤ (4 * S.prec h) * 2 ^ 2 * (12 * S.d2) := by gcongr
    _ = 12 * (16 * (S.prec h * S.d2)) := by ring
    _ ≤ 12 * (S.L1 ^ 2 * (S.prec h * S.d2)) := by gcongr
    _ = 12 * (S.prec h * S.L1 ^ 2 * S.d2) := by ring
    _ ≤ dirApproxThetaMax S.X := hY
    _ ≤ dirApproxThrMixed := hthr

/-- **`lem:forward-kl-test` (probabilistic part) under `eq:schedule`.**  On a coarse interval, with the forward moment
conditions at the `J + 2` quadrature nodes (`mixedTimeMomentConditions` with the constants `c₀ = 1/32`, `C₀ = 1`, `D = 12 d₂`,
`L = 12 L_h`: hypotheses, supplied by `lem:forward-posterior-moments` and the certificates), the median of `J_cov` exact-score
replicas is within `ϑ/𝔏₂` of `S*_KL` except with probability at most `exp(-9 J_cov/32)`.  All parameter hypotheses of
`approxKLExactStatistic_close_except` (guards, precision conditions, the Chebyshev margin `8·budget² ≤ (ϑ/𝔏₂)²`) are
discharged from the schedule. -/
theorem klExactStatistic_close_sched {ι : Type*} [Fintype ι] (prior : MeasureTheory.Measure (EuclideanSpace ℝ ι))
    [MeasureTheory.IsProbabilityMeasure prior] {h ϑ : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hϑ : DirApproxV3KLFraction S ϑ) (Jc : ℕ) (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hm : ∀ j : Fin (S.J + 2), Tests.mixedTimeMomentConditions prior s z cache
      (Tests.approxKLScale (Real.exp (3 * h)) S.J j) (1 / 32) 1 (12 * S.d2) (12 * S.tol h)) :
    (Tests.klArrayLaw (ι := ι) S.J Jc)
      {Gs | ϑ / S.L2 < |Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) (S.prec h) S.J Jc z cache Gs -
        Tests.approxKLTarget prior s (Real.exp (3 * h)) S.J z cache|} ≤
      ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hd1 : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  have htol1 := S.sched.retainedCal_one_le_tolerance hhi
  have htolD := S.sched.retainedCal_tolerance_le_d2 h
  have hL2 := S.L2_pos
  exact Tests.approxKLExactStatistic_close_except prior s (Real.exp (3 * h)) (S.prec h) (1 / 32) 1 1
    (12 * S.d2) (12 * S.tol h) (ϑ / S.L2) S.J Jc z cache hv1 hv2 (S.prec_pos h) (by norm_num) (by linarith)
    (by norm_num) (by linarith) (by linarith) (by linarith) hm (S.klPrecision_ok hlo hhi)
    (div_pos hϑ.pos hL2) (S.klBudget_chebyshev hlo hhi hϑ)


/-! ### The hypotheses of the dyadic certificate and of `lem:kl-euler-moments` -/

/-- **`3h ≤ τ_*(κ)`** (the time threshold of `lem:forward-posterior-moments`), from `h ≤ h_c ≤ 𝔏₂⁻⁷` and `12 ≤ κ 𝔏₂`
(`log (1 + x) ≥ x/2` for `0 < x ≤ 1`, `x = min {κ/2, 1}`). -/
theorem three_h_le_tauStar {h κ : ℝ} (hhi : h ≤ S.hC) (hκ : 0 < κ) (hκL : 12 ≤ κ * S.L2) :
    3 * h ≤ forwardMomentsTauStar κ := by
  have hL2 := S.L2_pos
  have hL16 := S.sixteen_le_L2
  have h7 := S.step_le_inv_L2_pow_seven hhi
  have h1 : 1 / S.L2 ^ 7 ≤ 1 / S.L2 := one_div_le_one_div_of_le hL2 (by
    calc S.L2 = S.L2 ^ 1 := (pow_one _).symm
      _ ≤ S.L2 ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num))
  have hh1 : h ≤ 1 / S.L2 := h7.trans h1
  set x := min (κ / 2) 1 with hx
  have hx0 : 0 < x := lt_min (by linarith) one_pos
  have hx1 : x ≤ 1 := min_le_right _ _
  have hx2 : x ≤ κ / 2 := min_le_left _ _
  have h6 : 6 * h ≤ x := by
    apply le_min
    · have : 6 * h ≤ 6 * (1 / S.L2) := by linarith
      have h12 : 12 / S.L2 ≤ κ := by rw [div_le_iff₀ hL2]; linarith
      have : 6 * (1 / S.L2) = (12 / S.L2) / 2 := by ring
      linarith
    · have : 6 * (1 / S.L2) ≤ 1 := by
        rw [show 6 * (1 / S.L2) = 6 / S.L2 by ring, div_le_one hL2]; linarith
      linarith
  unfold forwardMomentsTauStar
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
  have hinv : 1 - (1 + x)⁻¹ ≥ x / 2 := by
    rw [ge_iff_le, show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring, div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  linarith

omit S in
/-- The arithmetic of the dyadic errors: with `K_H ≤ K_c d₁`, `T₀ ≤ (B + 2) d₁`, `h² d₁ ≤ u`, `h ≤ u`, `q h d₁ ≤ h`
(`q = 2^{-J}`), the lower error `18 h² K_H` and the upper error `54 h² K_H + q h (6 K_H + 9 T₀)` are at most
`(60 K_c + 9 B + 18) u`. -/
theorem dyadic_arith {h d1 u Kc B KH T0 q : ℝ} (hh : 0 ≤ h) (hKc : 0 ≤ Kc) (hB : 0 ≤ B)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hKH : KH ≤ Kc * d1) (hT0 : T0 ≤ (B + 2) * d1) (hh2 : h ^ 2 * d1 ≤ u)
    (hhu : h ≤ u) (hqh : q * h * d1 ≤ h) :
    18 * h ^ 2 * KH ≤ (60 * Kc + 9 * B + 18) * u ∧
      54 * h ^ 2 * KH + q * h * (6 * KH + 9 * T0) ≤ (60 * Kc + 9 * B + 18) * u := by
  have hsq : 0 ≤ h ^ 2 := sq_nonneg h
  have k1 : h ^ 2 * KH ≤ Kc * u := by
    calc h ^ 2 * KH ≤ h ^ 2 * (Kc * d1) := mul_le_mul_of_nonneg_left hKH hsq
      _ = Kc * (h ^ 2 * d1) := by ring
      _ ≤ Kc * u := mul_le_mul_of_nonneg_left hh2 hKc
  have k2 : q * h * (6 * KH + 9 * T0) ≤ (6 * Kc + 9 * (B + 2)) * u := by
    have g1 : 6 * KH + 9 * T0 ≤ (6 * Kc + 9 * (B + 2)) * d1 := by
      have := mul_le_mul_of_nonneg_left hT0 (by norm_num : (0 : ℝ) ≤ 9)
      nlinarith
    calc q * h * (6 * KH + 9 * T0) ≤ (q * h) * ((6 * Kc + 9 * (B + 2)) * d1) :=
          mul_le_mul_of_nonneg_left g1 (by positivity)
      _ = (6 * Kc + 9 * (B + 2)) * (q * h * d1) := by ring
      _ ≤ (6 * Kc + 9 * (B + 2)) * h := mul_le_mul_of_nonneg_left hqh (by positivity)
      _ ≤ (6 * Kc + 9 * (B + 2)) * u := mul_le_mul_of_nonneg_left hhu (by positivity)
  have e1 : (60 * Kc + 9 * B + 18) * u = 60 * (Kc * u) + (9 * B + 18) * u := by ring
  have e2 : (6 * Kc + 9 * (B + 2)) * u = 6 * (Kc * u) + (9 * B + 18) * u := by ring
  have hBu : 0 ≤ (9 * B + 18) * u := by positivity
  have hKu : 0 ≤ Kc * u := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- The scale constants of the dyadic certificate, with `K₀ ≤ A d₁`: `K_c = C (A+1)/c + 1/2` (so `K_H ≤ K_c d₁`) and
`K_d = 60 K_c + 18 A/κ + 18`. -/
def dyadicKd (κ A : ℝ) : ℝ :=
  60 * (forwardMomentsConst κ * (A + 1) / forwardMomentsExp κ + 1 / 2) + 18 * A / κ + 18

/-- **`lem:dyadic-kl-certificate` under `eq:schedule`** (`v_+ = e^{3h}`, `J = ⌈C₀𝔏₁⌉`): the additive errors
`18h²K_H` and `54h²K_H + 2^{-J}h(6K_H + 9T₀)` of `dyadic_kl_certificate_exp` are at most `K_d 𝔏₂⁻⁷`
(`K₀' ≤ A d₁`, `h² d₁ ≤ 𝔏₂⁻¹³`, `2^{-J} d₁ ≤ 1`, `h ≤ 𝔏₂⁻⁷`); the hypotheses `1 ≤ J` and `3h ≤ τ_*(κ)` are discharged.
`Σ = klQuadratureSum` is the quadrature sum of `eq:kl-quadrature-nodes`; the KL is the forward KL from the starting
posterior to the Euler look-ahead posterior. -/
theorem dyadic_kl_certificate_sched {ι : Type*} [Fintype ι] (prior : MeasureTheory.Measure (EuclideanSpace ℝ ι))
    [MeasureTheory.IsProbabilityMeasure prior] {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {κ K0 A h : ℝ}
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (hκ : 0 < κ) (hκL : 12 ≤ κ * S.L2) (hA : 0 ≤ A) (hK0 : 0 ≤ K0)
    (hK0A : K0 ≤ A * S.d1) (hm : PosteriorExpMoment prior s z κ K0)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ^ 2 ≤ S.d1) :
    (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))).toReal -
        dyadicKd κ A / S.L2 ^ 7 ≤ klQuadratureSum prior s z mhat (Real.exp (3 * h)) S.J ∧
      klQuadratureSum prior s z mhat (Real.exp (3 * h)) S.J ≤
        2 * (InformationTheory.klDiv (Channel.posterior prior s z)
          (Channel.posterior prior (s + 3 * h) (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))).toReal +
        dyadicKd κ A / S.L2 ^ 7 := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hL2 := S.L2_pos
  have hL2one := S.L2_ge_one
  have hc := forwardMomentsExp_pos hκ
  have hC := (forwardMomentsConst_pos κ).le
  have hd1 := S.d1_pos
  have hd12 : S.d1 ≤ S.d2 := by
    show S.sched.common.d1 ≤ S.sched.common.L2 * S.sched.common.d1
    nlinarith
  obtain ⟨hlow, hup⟩ := dyadic_kl_certificate_exp prior hκ hK0 hm hcache hh.le
    (S.three_h_le_tauStar hhi hκ hκL) S.J S.sched.common.J_pos
  set Kc := forwardMomentsConst κ * (A + 1) / forwardMomentsExp κ + 1 / 2 with hKc
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hKH : forwardMomentsConst κ * (K0 + S.d1) / forwardMomentsExp κ + S.d1 / 2 ≤ Kc * S.d1 := by
    have : forwardMomentsConst κ * (K0 + S.d1) / forwardMomentsExp κ ≤
        forwardMomentsConst κ * (A * S.d1 + S.d1) / forwardMomentsExp κ := by
      apply div_le_div_of_nonneg_right _ hc.le
      exact mul_le_mul_of_nonneg_left (by linarith) hC
    have e : forwardMomentsConst κ * (A * S.d1 + S.d1) / forwardMomentsExp κ =
        forwardMomentsConst κ * (A + 1) / forwardMomentsExp κ * S.d1 := by ring
    rw [hKc]; nlinarith
  have hT0 : 2 * K0 / κ + 2 * S.d1 ≤ (2 * A / κ + 2) * S.d1 := by
    have : 2 * K0 / κ ≤ 2 * (A * S.d1) / κ := by
      apply div_le_div_of_nonneg_right _ hκ.le; linarith
    have e : 2 * (A * S.d1) / κ = 2 * A / κ * S.d1 := by ring
    nlinarith
  have hKH0 : 0 ≤ forwardMomentsConst κ * (K0 + S.d1) / forwardMomentsExp κ + S.d1 / 2 := by positivity
  have hh2 : h ^ 2 * S.d1 ≤ 1 / S.L2 ^ 7 := by
    have h2 := S.sched.retainedCal_h_sq_mul_d2_le hh.le hhi
    have : h ^ 2 * S.d1 ≤ h ^ 2 * S.d2 := mul_le_mul_of_nonneg_left hd12 (by positivity)
    refine (this.trans h2).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL2one (by norm_num))
  have h7 := S.step_le_inv_L2_pow_seven hhi
  have hhalf : (1 / 2 : ℝ) ^ S.J * S.d1 ≤ 1 := by
    calc (1 / 2 : ℝ) ^ S.J * S.d1 ≤ (1 / 2 : ℝ) ^ S.J * 2 ^ S.J :=
          mul_le_mul_of_nonneg_left S.d1_le_two_pow (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have h4 : (1 / 2 : ℝ) ^ S.J * h * S.d1 ≤ h := by
    calc (1 / 2 : ℝ) ^ S.J * h * S.d1 = h * ((1 / 2 : ℝ) ^ S.J * S.d1) := by ring
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left hhalf hh.le
      _ = h := mul_one h
  have hA' : 0 ≤ 2 * A / κ := by positivity
  have hKdu : dyadicKd κ A / S.L2 ^ 7 = (60 * Kc + 9 * (2 * A / κ) + 18) * (1 / S.L2 ^ 7) := by
    unfold dyadicKd; ring
  have hT0' : 2 * K0 / κ + 2 * S.d1 ≤ (2 * A / κ + 2) * S.d1 := hT0
  obtain ⟨a1, a2⟩ := dyadic_arith (h := h) (d1 := S.d1) (u := 1 / S.L2 ^ 7) (Kc := Kc) (B := 2 * A / κ)
    (KH := forwardMomentsConst κ * (K0 + S.d1) / forwardMomentsExp κ + S.d1 / 2)
    (T0 := 2 * K0 / κ + 2 * S.d1) (q := (1 / 2 : ℝ) ^ S.J) hh.le hKc0 hA' (by positivity)
    (by positivity) hKH hT0' hh2 h7 h4
  rw [hKdu]
  exact ⟨by linarith, by linarith⟩


/-- **`lem:kl-euler-moments` under `eq:schedule`**: the explicit smallness conditions `γ̄ ≤ c/2`, `γ̄ C K₀' ≤ c/4`
(`γ̄ = (v_+-1)²/2`, `v_+ = e^{3h}`, `c = forwardMomentsExp κ`, `C = forwardMomentsConst κ`) hold on a coarse interval when
`K₀' ≤ A d₁`, `36 ≤ c 𝔏₂` and `72 C A ≤ c 𝔏₂` (`h² d₁ ≤ 𝔏₂⁻¹³`, `h ≤ 𝔏₂⁻⁷`; absolute constants against `𝔏₂`), and the hypothesis
`v_+ ≤ 1 + min(κ/2, 1)` follows from `3h ≤ τ_*(κ)`. -/
theorem klEuler_smallness {h κ K0 A : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (hκ : 0 < κ)
    (hκL : 12 ≤ κ * S.L2) (hA : 0 ≤ A) (hK0 : 0 ≤ K0) (hK0A : K0 ≤ A * S.d1)
    (hcL : 36 ≤ forwardMomentsExp κ * S.L2) (hcA : 72 * forwardMomentsConst κ * A ≤ forwardMomentsExp κ * S.L2) :
    1 ≤ Real.exp (3 * h) ∧ Real.exp (3 * h) ≤ 1 + min (κ / 2) 1 ∧
      (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2 ∧
      (Real.exp (3 * h) - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0) ≤ forwardMomentsExp κ / 4 := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hL2 := S.L2_pos
  have hL2one := S.L2_ge_one
  have hc := forwardMomentsExp_pos hκ
  have hC := (forwardMomentsConst_pos κ).le
  have h3 := S.three_h_le_tauStar hhi hκ hκL
  have hvp2 := exp_le_of_le_forwardMomentsTauStar hκ h3
  obtain ⟨hv1, -, -, hv4, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hd12 : S.d1 ≤ S.d2 := by
    show S.sched.common.d1 ≤ S.sched.common.L2 * S.sched.common.d1
    have := S.d1_pos
    nlinarith
  have hh2 : h ^ 2 * S.d1 ≤ 1 / S.L2 := by
    have h2 := S.sched.retainedCal_h_sq_mul_d2_le hh.le hhi
    have : h ^ 2 * S.d1 ≤ h ^ 2 * S.d2 := mul_le_mul_of_nonneg_left hd12 (by positivity)
    refine (this.trans h2).trans ?_
    exact one_div_le_one_div_of_le hL2 (by
      calc S.L2 = S.L2 ^ 1 := (pow_one _).symm
        _ ≤ S.L2 ^ 13 := pow_le_pow_right₀ hL2one (by norm_num))
  have hh2' : h ^ 2 ≤ 1 / S.L2 := by
    have : h ^ 2 ≤ h ^ 2 * S.d1 := by
      have := S.sched.common.one_lt_d1
      have h1 : (1 : ℝ) ≤ S.d1 := this.le
      nlinarith [sq_nonneg h]
    exact this.trans hh2
  refine ⟨hv1, hvp2, ?_, ?_⟩
  · have : (Real.exp (3 * h) - 1) ^ 2 ≤ 36 / S.L2 := by
      have : 36 * h ^ 2 ≤ 36 * (1 / S.L2) := by linarith
      calc (Real.exp (3 * h) - 1) ^ 2 ≤ 36 * h ^ 2 := hv4
        _ ≤ 36 * (1 / S.L2) := this
        _ = 36 / S.L2 := by ring
    have h36 : 36 / S.L2 ≤ forwardMomentsExp κ := by rw [div_le_iff₀ hL2]; linarith
    linarith
  · have e1 : (Real.exp (3 * h) - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0) ≤
        18 * h ^ 2 * (forwardMomentsConst κ * K0) := by
      have := mul_le_mul_of_nonneg_right hv4 (mul_nonneg hC hK0)
      nlinarith
    have e2 : 18 * h ^ 2 * (forwardMomentsConst κ * K0) ≤ 18 * h ^ 2 * (forwardMomentsConst κ * (A * S.d1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK0A hC) (by positivity)
    have e3 : 18 * h ^ 2 * (forwardMomentsConst κ * (A * S.d1)) =
        18 * (forwardMomentsConst κ * A) * (h ^ 2 * S.d1) := by ring
    have e4 : 18 * (forwardMomentsConst κ * A) * (h ^ 2 * S.d1) ≤
        18 * (forwardMomentsConst κ * A) * (1 / S.L2) :=
      mul_le_mul_of_nonneg_left hh2 (by positivity)
    have e5 : 18 * (forwardMomentsConst κ * A) * (1 / S.L2) ≤ forwardMomentsExp κ / 4 := by
      rw [show 18 * (forwardMomentsConst κ * A) * (1 / S.L2) = (18 * (forwardMomentsConst κ * A)) / S.L2 by ring,
        div_le_iff₀ hL2]
      nlinarith
    linarith


/-- **`lem:kl-euler-moments` under `eq:schedule`** (`v_+ = e^{3h}`): the conclusion of `kl_euler_moments` with the
explicit smallness conditions and `v_+ ≤ 1 + min(κ/2, 1)` discharged by `klEuler_smallness`. -/
theorem klEuler_moments_sched {ι : Type*} [Fintype ι] (prior : MeasureTheory.Measure (EuclideanSpace ℝ ι))
    [MeasureTheory.IsProbabilityMeasure prior] {s : ℝ} {z : EuclideanSpace ℝ ι} {h κ K0 A L ε : ℝ}
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (hκ : 0 < κ) (hκL : 12 ≤ κ * S.L2) (hA : 0 ≤ A) (hK0 : 0 ≤ K0)
    (hK0A : K0 ≤ A * S.d1) (hm : PosteriorExpMoment prior s z κ K0) (hL : 0 ≤ L)
    (h0 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s 1 z z)) ≤ L)
    (h1 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))) ≤ L)
    (hKL : (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))).toReal ≤ ε)
    (hcL : 36 ≤ forwardMomentsExp κ * S.L2)
    (hcA : 72 * forwardMomentsConst κ * A ≤ forwardMomentsExp κ * S.L2) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (klScale (Real.exp (3 * h)) θ) z
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale (Real.exp (3 * h)) θ)))) ≤
      Real.exp ε * (L + (Real.exp (3 * h) - 1) ^ 2 / 2 *
        (Real.exp 1 * (4 * (forwardMomentsConst κ * K0) / forwardMomentsExp κ) ^ 2 +
          (8 / forwardMomentsExp κ) ^ 2)) ∧
    (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log (klScale (Real.exp (3 * h)) θ))
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale (Real.exp (3 * h)) θ)))).toReal ≤
      ε + (Real.exp (3 * h) - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0 / forwardMomentsExp κ) := by
  obtain ⟨hv1, hv2, hs1, hs2⟩ := S.klEuler_smallness hlo hhi hκ hκL hA hK0 hK0A hcL hcA
  exact kl_euler_moments prior hκ hK0 hm hv1 hv2 hL h0 h1 hKL hs1 hs2 hθ0 hθ1

omit S in
/-- **Soundness margin of the forward KL test (arithmetic)**: acceptance `Ŝ ≤ κ_mix/𝔏₂`, replica score error `ϑ/𝔏₂`
(`eq:prescribed-score-error`), exact median error `ϑ/𝔏₂` (`klExactStatistic_close_sched`) and the dyadic lower bound
`KL - E ≤ S*` give `KL ≤ (κ_mix + 2ϑ)/𝔏₂ + E`. -/
theorem klSound_margin {Shat Sk Sstar KL E L2 κ ϑ : ℝ} (hacc : Shat ≤ κ / L2)
    (hscore : |Shat - Sk| ≤ ϑ / L2) (hcheb : |Sk - Sstar| ≤ ϑ / L2) (hdyad : KL - E ≤ Sstar) :
    KL ≤ (κ + 2 * ϑ) / L2 + E := by
  have h1 := (abs_le.1 hscore).1
  have h2 := (abs_le.1 hcheb).1
  have : (κ + 2 * ϑ) / L2 = κ / L2 + ϑ / L2 + ϑ / L2 := by ring
  linarith

omit S in
/-- **Completeness margin of the forward KL test (arithmetic, Jeffreys-free)**: forward KL at most `θ c/𝔏₂`, the dyadic upper
bound `S* ≤ 2 KL + E`, exact median error `ϑ/𝔏₂` and replica score error `ϑ/𝔏₂` give `Ŝ ≤ (2 θ c + 2 ϑ)/𝔏₂ + E`; so the test accepts at
`κ_mix/𝔏₂` as soon as `2 θ c + 2 ϑ + 𝔏₂ E ≤ κ_mix`. -/
theorem klComplete_margin {Shat Sk Sstar KL E L2 κ ϑ θc : ℝ} (hL2 : 0 < L2) (hKL : KL ≤ θc / L2)
    (hdyad : Sstar ≤ 2 * KL + E) (hscore : |Shat - Sk| ≤ ϑ / L2) (hcheb : |Sk - Sstar| ≤ ϑ / L2)
    (hmargin : 2 * θc + 2 * ϑ + L2 * E ≤ κ) : Shat ≤ κ / L2 := by
  have h1 := (abs_le.1 hscore).2
  have h2 := (abs_le.1 hcheb).2
  have hE : E ≤ (L2 * E) / L2 := by field_simp; exact le_refl _
  have : κ / L2 ≥ (2 * θc + 2 * ϑ + L2 * E) / L2 := div_le_div_of_nonneg_right hmargin hL2.le
  have e : (2 * θc + 2 * ϑ + L2 * E) / L2 = 2 * (θc / L2) + ϑ / L2 + ϑ / L2 + (L2 * E) / L2 := by ring
  linarith

end DirApproxSchedData

/-- **The numerical hypotheses of the forward KL pieces on a coarse interval** (bundle). -/
structure DirApproxV3KLMargins (S : DirApproxSchedData) (h ϑ : ℝ) : Prop where
  three_h : 3 * h ≤ Real.log 2
  scale_range : 1 ≤ Real.exp (3 * h) ∧ Real.exp (3 * h) ≤ 2
  guards : 1 ≤ 12 * S.d2 ∧ 1 ≤ 12 * S.tol h ∧ 12 * S.tol h ≤ 12 * S.d2
  parameter_margin : h * S.tol h + h ^ 2 * S.d2 + (1 / 2 : ℝ) ^ S.J * h * S.d1 ≤ 3 / S.L2 ^ 4
  chebyshev : 8 * (S.klBudget h) ^ 2 ≤ (ϑ / S.L2) ^ 2
  precision : ∀ j : Fin (S.J + 2),
    Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j * 2 ^ 2 * (12 * S.d2) ≤ dirApproxThrMixed

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- **The calibration of the forward KL program under `eq:schedule`**: on every coarse interval `h_f ≤ h ≤ h_c` the numerical
hypotheses of the forward KL test, of the dyadic certificate and of the Chebyshev margin hold. -/
theorem klMargins {h ϑ : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (hϑ : DirApproxV3KLFraction S ϑ) :
    DirApproxV3KLMargins S h ϑ := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hd1 : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  have htol1 := S.sched.retainedCal_one_le_tolerance hhi
  have htolD := S.sched.retainedCal_tolerance_le_d2 h
  exact { three_h := S.three_h_le_log_two hlo hhi
          scale_range := ⟨hv1, hv2⟩
          guards := ⟨by linarith, by linarith, by linarith⟩
          parameter_margin := S.forwardKL_parameter_margin hlo hhi
          chebyshev := S.klBudget_chebyshev hlo hhi hϑ
          precision := S.klPrecision_ok hlo hhi }

end DirApproxSchedData







end SqrtDiffusion.Parameters
