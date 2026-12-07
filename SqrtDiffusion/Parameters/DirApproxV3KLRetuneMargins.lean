import SqrtDiffusion.Parameters.DirApproxV3KLSchedMargins
import SqrtDiffusion.Parameters.DirApproxV3KLRetuneCoef

/-! # Retuning the forward KL stage of the schedule to a small exponent `c₀`

`docs/implementation/T5-v3-kl-retune.md`.  `DirApproxV3KLSchedMargins` calibrates the forward KL stage at the hard-wired constants
`c₀ = 1/32`, `C₀ = 1`, rate `1`, `D = 12 𝔡₂`, `L = 12 L_h` (those of `schedMixedConsts`).  The exponential moment of the forward KL localization at the quadrature posteriors
is only derivable from the starting event at an exponent `c₀ ≤ 1/131 · 16 d₁/(40 d₁ + 1218)` (`T5-v3-good-event.md`, Section 3), so `c₀` has to be small.  Here the same
calibration is proved for every `c₀ = c ∈ [10⁻⁶, 1]` (`10⁻⁶ = SqrtDiffusion.RhoJ.ExpG.thetaLo`), with `C₀ = 1`, rate `1`, `D = 12 𝔡₂`, `L = 12 L_h`:

* `klRetuneCoef c`, `klRetuneThr c`: the conditioning coefficient and precision threshold of the mixed-time component bound at `c₀ = c`
  (the former `dirApproxCoefMixed`, `dirApproxThrMixed`); `klRetuneCoef_le_abs`: `≤ 2.24 · 10¹⁵`;
* `ten_pow_54_le_L1`: `10⁵⁴ ≤ 𝔏₁` (the slack of `K_l^{min}` in `DirApproxSchedData`; the retuned coefficients are absorbed here, no new lower bound on `C_{𝔏₁}`);
* `klBudgetExp`, `klBudgetExp_le`, `klBudgetExp_chebyshev`: the replica budget is `≤ 2·10⁶ C 𝔏₂⁻⁴` and `8·budget² ≤ (ϑ/𝔏₂)²`;
* `klPrecisionExp_ok`: `a_j · 2² · (12 𝔡₂) ≤ klRetuneThr c` at every quadrature point;
* `klExactStatistic_close_sched_exp`: `lem:forward-kl-test` for the exact-score median with all parameter hypotheses discharged, the forward moments at `c₀ = c` a hypothesis;
* `DirApproxV3KLMarginsExp`, `klMarginsExp`: the bundle.
-/

noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

/-- The conditioning coefficient of the retuned forward KL stage: `c₀/2 = c/2`, `C₀ + c₀ = 1 + c`, rate `1`. -/
def klRetuneCoef (c : ℝ) : ℝ := conditioningRadiusCoefficient (c / 2) (1 + c) 1

/-- The precision threshold of the retuned forward KL stage. -/
def klRetuneThr (c : ℝ) : ℝ := conditioningPrecisionThreshold (c / 2) (klRetuneCoef c)

theorem one_le_klRetuneCoef {c : ℝ} (hc : 0 < c) : 1 ≤ klRetuneCoef c :=
  (conditioningRadiusCoefficient_control (C₀ := 1 + c) (rate := 1) (by linarith : 0 < c / 2)).1

theorem klRetuneCoef_ge {c : ℝ} (hc : 0 < c) : 8 / (3 * c) ≤ klRetuneCoef c := by
  have h := conditioningRadiusCoefficient_ge (c := c / 2) (C₀ := 1 + c) (by linarith)
  have e : 4 / (3 * (c / 2)) = 8 / (3 * c) := by field_simp; ring
  rw [e] at h
  exact h

theorem klRetuneCoef_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : klRetuneCoef c ≤ 2240 / c ^ 2 := by
  have h := conditioningRadiusCoefficient_le (c := c / 2) (C₀ := 1 + c) (by linarith) (by linarith) (by linarith)
  have e : 560 / (c / 2) ^ 2 = 2240 / c ^ 2 := by field_simp; ring
  rw [e] at h
  exact h

theorem klRetuneCoef_le_abs {c : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1) : klRetuneCoef c ≤ 2.3 * 10 ^ 15 := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  refine (klRetuneCoef_le hc0 hc1).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : (1 / 10 ^ 6 : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
  nlinarith

theorem klRetuneThr_ge {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : (1 / (128 * klRetuneCoef c)) ^ 2 ≤ klRetuneThr c := by
  refine conditioningPrecisionThreshold_ge (by linarith) (by linarith) ?_
  have := klRetuneCoef_ge hc
  have e : 4 / (3 * (c / 2)) = 8 / (3 * c) := by field_simp; ring
  rw [e]; exact this

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- The slack of `K_l^{min}`: `10⁵⁴ ≤ 𝔏₁` (`M ≥ 1`, `K_l^{min} = (10⁹ M)⁶`).  The retuned coefficients are absorbed here. -/
theorem ten_pow_54_le_L1 : (10 : ℝ) ^ 54 ≤ S.L1 := by
  refine S.K_le_L1 (le_dirApproxKlMin' (n := 6) le_rfl ?_)
  have h1 := (dirApproxM_ge S.X).1
  calc (10 : ℝ) ^ 54 = (10 ^ 9 * 1) ^ 6 := by norm_num
    _ ≤ (10 ^ 9 * dirApproxM S.X) ^ 6 := by gcongr

/-! ### The replica budget of `lem:forward-kl-test` at the exponent `c` -/

/-- The replica budget of the forward KL test with `c₀ = c`, `C₀ = 1`, rate `1`, `D = 12 d₂`, `p = 2`, `L = 12 L_h`. -/
def klBudgetExp (c h : ℝ) : ℝ :=
  Tests.approxKLReplicaBudget (Real.exp (3 * h)) (S.prec h) S.J c 1 1 (12 * S.d2) 2 (12 * S.tol h)

/-- The node budget is at most `(8064 C + 1024) L + 4` (`L = 12 L_h`, `C = klRetuneCoef c`). -/
theorem klNodeBudgetExp_le {c h : ℝ} (hc : 0 < c) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (j : Fin (S.J + 2)) :
    Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J c 1 1 (12 * S.d2) 2 (12 * S.tol h) j ≤
      (8064 * klRetuneCoef c + 1024) * (12 * S.tol h) + 4 := by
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
  have hκ := one_le_klRetuneCoef hc
  have hrad := Posterior.conditioningFineRadiusSq_precision_le (C := klRetuneCoef c) (D := 12 * S.d2)
    (p := 2) (a := a) (ε := 1) (by linarith) (by linarith) le_rfl ha0 ha1 hprec
  have hradsq : Tests.mixedTimeRadius c 1 1 (12 * S.d2) 2 a ^ 2 =
      Posterior.conditioningFineRadiusSq (klRetuneCoef c) (12 * S.d2) 2 a := by
    unfold Tests.mixedTimeRadius Posterior.conditioningChosenRadius klRetuneCoef
    exact Real.sq_sqrt (Posterior.conditioningFineRadiusSq_nonneg (C := conditioningRadiusCoefficient (c / 2) (1 + c) 1)
      (by have := one_le_klRetuneCoef hc; unfold klRetuneCoef at this; linarith) (by linarith) (by norm_num) ha0 ha1)
  have htol1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
  have hL0 : 0 ≤ 12 * S.tol h := by linarith
  have hsq : Real.sqrt a ≤ 1 := by
    rw [Real.sqrt_le_one]; exact ha1
  have hexp : Real.exp (-1 * 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have hexp0 := Real.exp_pos (-1 * 2)
  have hsqn := Real.sqrt_nonneg a
  have hradbound : a * 2 * Posterior.conditioningFineRadiusSq (klRetuneCoef c) (12 * S.d2) 2 a ≤
      klRetuneCoef c * (3 * 1 / 2 + 2 * Real.sqrt 1) := hrad
  rw [Real.sqrt_one] at hradbound
  unfold Tests.approxKLNodeBudget Tests.mixedTimeEvenBudget Tests.mixedTimeOddBudget
  rw [← ha]
  rw [hradsq]
  have e1 : 2304 * a * 2 * Posterior.conditioningFineRadiusSq (klRetuneCoef c) (12 * S.d2) 2 a * (12 * S.tol h) =
      2304 * (a * 2 * Posterior.conditioningFineRadiusSq (klRetuneCoef c) (12 * S.d2) 2 a) * (12 * S.tol h) := by
    ring
  have hE : 2304 * a * 2 * Posterior.conditioningFineRadiusSq (klRetuneCoef c) (12 * S.d2) 2 a *
      (12 * S.tol h) ≤ 8064 * klRetuneCoef c * (12 * S.tol h) := by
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

/-- **The replica budget of `lem:forward-kl-test` at the exponent `c` is `O(𝔏₂⁻⁴)`**: `budget ≤ 2·10⁶ C 𝔏₂⁻⁴`, `C = klRetuneCoef c`, for `0 < c ≤ 1`
(`h L_h = 𝔏₂⁻⁴`, `h² d₂ ≤ 𝔏₂⁻¹³`; the trace budget `8(1+c)D/c ≤ 72 C 𝔡₂`). -/
theorem klBudgetExp_le {c h : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    S.klBudgetExp c h ≤ 2 * 10 ^ 6 * klRetuneCoef c * (1 / S.L2 ^ 4) := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ :=
    Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hκ := one_le_klRetuneCoef hc
  have hCc : 8 / 3 ≤ klRetuneCoef c * c := by
    have := klRetuneCoef_ge hc
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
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
  set Bb := (8064 * klRetuneCoef c + 1024) * (12 * S.tol h) + 4 with hBb
  have hBb0 : 0 ≤ Bb := by rw [hBb]; positivity
  have hnode := fun j => S.klNodeBudgetExp_le hc hlo hhi j
  have hnn : ∀ j : Fin (S.J + 2), 0 ≤ Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J c 1 1
      (12 * S.d2) 2 (12 * S.tol h) j := fun j =>
    Tests.approxKLNodeBudget_nonneg (Real.exp (3 * h)) (S.prec h) hv1 S.J c 1 1 (12 * S.d2) 2
      (12 * S.tol h) (by linarith) (by norm_num) (S.prec_pos h).le j
  have hw0 := Tests.approxKLWeight_nonneg S.J
  have hwsum := Tests.approxKLWeight_sum_fin S.J
  have hsum : ∑ j : Fin (S.J + 2), Tests.approxKLWeight S.J j *
      Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J c 1 1 (12 * S.d2) 2 (12 * S.tol h) j ≤ Bb := by
    calc _ ≤ ∑ j : Fin (S.J + 2), Tests.approxKLWeight S.J j * Bb :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hnode j) (hw0 j)
      _ = Bb := by rw [← Finset.sum_mul, hwsum, one_mul]
  have hn0 := hnode 0
  unfold klBudgetExp Tests.approxKLReplicaBudget
  have htb : Tests.mixedTimeTraceBudget c 1 (12 * S.d2) ≤ 72 * klRetuneCoef c * S.d2 := by
    unfold Tests.mixedTimeTraceBudget
    rw [div_le_iff₀ hc]
    nlinarith
  have hv0 : 0 ≤ Real.exp (3 * h) - 1 := by linarith
  have p1 : (Real.exp (3 * h) - 1) * (∑ j : Fin (S.J + 2), Tests.approxKLWeight S.J j *
      Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J c 1 1 (12 * S.d2) 2 (12 * S.tol h) j +
      Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J c 1 1 (12 * S.d2) 2 (12 * S.tol h) 0) ≤
      (6 * h) * (2 * Bb) := by
    refine mul_le_mul hv3 (by linarith) ?_ (by linarith)
    have hs0 : 0 ≤ ∑ j : Fin (S.J + 2), Tests.approxKLWeight S.J j *
      Tests.approxKLNodeBudget (Real.exp (3 * h)) (S.prec h) S.J c 1 1 (12 * S.d2) 2 (12 * S.tol h) j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (hnn j)
    have h00 := hnn 0
    linarith
  have p2 : (Real.exp (3 * h) - 1) ^ 2 * Tests.mixedTimeTraceBudget c 1 (12 * S.d2) ≤
      36 * h ^ 2 * (72 * klRetuneCoef c * S.d2) := by
    have hT0 : 0 ≤ Tests.mixedTimeTraceBudget c 1 (12 * S.d2) := by
      unfold Tests.mixedTimeTraceBudget; positivity
    calc (Real.exp (3 * h) - 1) ^ 2 * Tests.mixedTimeTraceBudget c 1 (12 * S.d2)
        ≤ (36 * h ^ 2) * Tests.mixedTimeTraceBudget c 1 (12 * S.d2) := mul_le_mul_of_nonneg_right hv4 hT0
      _ ≤ (36 * h ^ 2) * (72 * klRetuneCoef c * S.d2) :=
          mul_le_mul_of_nonneg_left htb (by positivity)
  have p3 : (Real.exp (3 * h) ^ 2 - 1) / 2 * (12 * S.tol h) ≤ 9 * h * (12 * S.tol h) := by
    have : (Real.exp (3 * h) ^ 2 - 1) / 2 ≤ 9 * h := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have e1 : (6 * h) * (2 * Bb) = 12 * ((8064 * klRetuneCoef c + 1024) * 12 * (h * S.tol h) + 4 * h) := by
    rw [hBb]; ring
  have e3 : 9 * h * (12 * S.tol h) = 108 * (h * S.tol h) := by ring
  rw [hu] at e1 e3
  have e2 : 36 * h ^ 2 * (72 * klRetuneCoef c * S.d2) = 2592 * klRetuneCoef c * (h ^ 2 * S.d2) := by ring
  have hCh : klRetuneCoef c * (h ^ 2 * S.d2) ≤ klRetuneCoef c * (1 / S.L2 ^ 4) :=
    mul_le_mul_of_nonneg_left hh2d (by linarith)
  have hfinal : 12 * ((8064 * klRetuneCoef c + 1024) * 12 * (1 / S.L2 ^ 4) + 4 * h) +
      2592 * klRetuneCoef c * (h ^ 2 * S.d2) + 108 * (1 / S.L2 ^ 4) ≤
      2 * 10 ^ 6 * klRetuneCoef c * (1 / S.L2 ^ 4) := by
    have hCu : 1 / S.L2 ^ 4 ≤ klRetuneCoef c * (1 / S.L2 ^ 4) := by nlinarith
    nlinarith
  linarith

/-- **The Chebyshev margin of `lem:forward-kl-test` for `δ = ϑ/𝔏₂` at the exponent `c ∈ [10⁻⁶, 1]`** (hypothesis `hB` of
`approxKLExactStatistic_close_except`): `8 · budget² ≤ (ϑ/𝔏₂)²`.  No new lower bound on `C_{𝔏₁}`: `2·10⁶ C ≤ 5·10²¹ ≤ 10⁵⁴ ≤ 𝔏₁`. -/
theorem klBudgetExp_chebyshev {c h ϑ : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hϑ : DirApproxV3KLFraction S ϑ) : 8 * (S.klBudgetExp c h) ^ 2 ≤ (ϑ / S.L2) ^ 2 := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hB0 : 0 ≤ S.klBudgetExp c h :=
    Tests.approxKLReplicaBudget_nonneg _ _ hv1 _ _ _ _ _ _ _ (by linarith) (by
      have : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
      show (1 : ℝ) ≤ 12 * S.d2
      linarith) (by
      have : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
      show (1 : ℝ) ≤ 1 * (12 * S.d2); linarith) (by
      have := S.sched.retainedCal_one_le_tolerance hhi; show (1 : ℝ) ≤ 12 * S.tol h; linarith)
      (by norm_num) (S.prec_pos h).le
  have hbud := S.klBudgetExp_le hc0 hc1 hlo hhi
  have hCabs := klRetuneCoef_le_abs hc hc1
  have h54 := S.ten_pow_54_le_L1
  have hK : 2 * 10 ^ 6 * klRetuneCoef c ≤ S.L1 := by
    have : 2 * 10 ^ 6 * klRetuneCoef c ≤ 2 * 10 ^ 6 * (2.3 * 10 ^ 15) := by gcongr
    norm_num at this h54 ⊢
    linarith
  have hL2 := S.L2_pos
  have hL1 := S.L1_ge
  have hp4 : 0 < S.L2 ^ 4 := by positivity
  have hu0 : 0 < 1 / S.L2 ^ 4 := by positivity
  have hB1 : S.klBudgetExp c h ≤ S.L1 * (1 / S.L2 ^ 4) :=
    hbud.trans (mul_le_mul_of_nonneg_right hK hu0.le)
  have hsq : (S.klBudgetExp c h) ^ 2 ≤ (S.L1 * (1 / S.L2 ^ 4)) ^ 2 := pow_le_pow_left₀ hB0 hB1 2
  have h8 := S.L1_pow_eight_le_L2
  have hL16 := S.sixteen_le_L2
  have hL14 : S.L1 ^ 4 ≤ S.L1 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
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
    have : 8 * S.L1 ^ 2 * S.L2 ^ 2 * S.L1 ^ 2 ≤ ϑ ^ 2 * S.L1 ^ 2 * S.L2 ^ 8 := by
      have h6 : 8 * S.L1 ^ 4 * S.L2 ^ 2 ≤ S.L2 ^ 6 * S.L2 ^ 2 :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
      have h7 : S.L2 ^ 8 ≤ (ϑ * S.L1) ^ 2 * S.L2 ^ 8 := by nlinarith [pow_pos hL2 8]
      nlinarith
    nlinarith
  calc 8 * (S.klBudgetExp c h) ^ 2 ≤ 8 * (S.L1 * (1 / S.L2 ^ 4)) ^ 2 := by linarith
    _ ≤ _ := hfin

/-! ### The precision condition and the exact-score median -/

/-- **The precision condition of `lem:forward-kl-test` at every quadrature point, at the exponent `c ∈ [10⁻⁶, 1]`**:
`a_j · 2² · (12 d₂) ≤ klRetuneThr c` (`a_j ≤ 4 a_h`; `12 a_h 𝔏₁² 𝔡₂ ≤ 1/(64 𝔏₂) ≤ (128 C)⁻²` as `256 C² ≤ 1.4·10³³ (≈ 256·(2.3·10¹⁵)²) ≤ 𝔏₂`). -/
theorem klPrecisionExp_ok {c h : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (j : Fin (S.J + 2)) :
    Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j * 2 ^ 2 * (12 * S.d2) ≤ klRetuneThr c := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hap := S.prec_pos h
  have hd := S.d2_pos
  have hL1 := S.L1_ge
  have hpb := Tests.approxKLPrecision_le hv1 hv2 hap.le S.J j
  have hY := S.Y_le hhi (K := 12) (le_dirApproxKlMin (by
    have := (dirApproxM_ge S.X).1; nlinarith))
  have hθ : S.A.θ ≤ 1 / 64 := S.theta_le_max.trans S.thetaMax_le_sixtyfourth
  have hθ0 := S.A.θ_pos
  have hL2 := S.L2_pos
  have hL1sq : (16 : ℝ) ≤ S.L1 ^ 2 := by nlinarith
  have hCabs := klRetuneCoef_le_abs hc hc1
  have hC1 := one_le_klRetuneCoef hc0
  have h54 := S.ten_pow_54_le_L1
  have hL12 := S.L1_le_L2
  have hthr := klRetuneThr_ge hc0 hc1
  -- `W := 12 a_h 𝔏₁² 𝔡₂ ≤ 1/(64 𝔏₂)` and `(128 C)² · (1/(64 𝔏₂)) ≤ 1`
  have hW : 12 * (S.prec h * S.L1 ^ 2 * S.d2) ≤ 1 / (64 * S.L2) := by
    refine hY.trans ?_
    calc S.A.θ / S.L2 ≤ (1 / 64) / S.L2 := div_le_div_of_nonneg_right hθ hL2.le
      _ = 1 / (64 * S.L2) := by field_simp
  have hC2 : (128 * klRetuneCoef c) ^ 2 * (1 / (64 * S.L2)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    have : (128 * klRetuneCoef c) ^ 2 ≤ (128 * (2.3 * 10 ^ 15)) ^ 2 := by gcongr
    norm_num at this h54 ⊢
    nlinarith
  have hq : 12 * (S.prec h * S.L1 ^ 2 * S.d2) ≤ (1 / (128 * klRetuneCoef c)) ^ 2 := by
    refine hW.trans ?_
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 : 0 ≤ S.prec h * S.d2 := by positivity
  calc Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j * 2 ^ 2 * (12 * S.d2)
      ≤ (4 * S.prec h) * 2 ^ 2 * (12 * S.d2) := by gcongr
    _ = 12 * (16 * (S.prec h * S.d2)) := by ring
    _ ≤ 12 * (S.L1 ^ 2 * (S.prec h * S.d2)) := by gcongr
    _ = 12 * (S.prec h * S.L1 ^ 2 * S.d2) := by ring
    _ ≤ (1 / (128 * klRetuneCoef c)) ^ 2 := hq
    _ ≤ klRetuneThr c := hthr

/-- **`lem:forward-kl-test` (probabilistic part) at the exponent `c ∈ [10⁻⁶, 1]`**: on a coarse interval, with the forward moment conditions at the `J + 2`
quadrature nodes (`mixedTimeMomentConditions` with `c₀ = c`, `C₀ = 1`, `D = 12 d₂`, `L = 12 L_h`: hypotheses), the median of `J_cov` exact-score replicas is
within `ϑ/𝔏₂` of `S*_KL` except with probability at most `exp(-9 J_cov/32)`.  All parameter hypotheses are discharged from the schedule. -/
theorem klExactStatistic_close_sched_exp {ι : Type*} [Fintype ι] (prior : MeasureTheory.Measure (EuclideanSpace ℝ ι))
    [MeasureTheory.IsProbabilityMeasure prior] {c h ϑ : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1) (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (hϑ : DirApproxV3KLFraction S ϑ) (Jc : ℕ) (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hm : ∀ j : Fin (S.J + 2), Tests.mixedTimeMomentConditions prior s z cache
      (Tests.approxKLScale (Real.exp (3 * h)) S.J j) c 1 (12 * S.d2) (12 * S.tol h)) :
    (Tests.klArrayLaw (ι := ι) S.J Jc)
      {Gs | ϑ / S.L2 < |Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) (S.prec h) S.J Jc z cache Gs -
        Tests.approxKLTarget prior s (Real.exp (3 * h)) S.J z cache|} ≤
      ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hd1 : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  have htol1 := S.sched.retainedCal_one_le_tolerance hhi
  have htolD := S.sched.retainedCal_tolerance_le_d2 h
  have hL2 := S.L2_pos
  exact Tests.approxKLExactStatistic_close_except prior s (Real.exp (3 * h)) (S.prec h) c 1 1
    (12 * S.d2) (12 * S.tol h) (ϑ / S.L2) S.J Jc z cache hv1 hv2 (S.prec_pos h) hc0 (by linarith)
    (by norm_num) (by linarith) (by linarith) (by linarith) hm (fun j => S.klPrecisionExp_ok hc hc1 hlo hhi j)
    (div_pos hϑ.pos hL2) (S.klBudgetExp_chebyshev hc hc1 hlo hhi hϑ)

end DirApproxSchedData

/-- **The numerical hypotheses of the forward KL pieces on a coarse interval at the exponent `c`** (bundle, the analogue of `DirApproxV3KLMargins`). -/
structure DirApproxV3KLMarginsExp (S : DirApproxSchedData) (c h ϑ : ℝ) : Prop where
  three_h : 3 * h ≤ Real.log 2
  scale_range : 1 ≤ Real.exp (3 * h) ∧ Real.exp (3 * h) ≤ 2
  guards : 1 ≤ 12 * S.d2 ∧ 1 ≤ 12 * S.tol h ∧ 12 * S.tol h ≤ 12 * S.d2
  parameter_margin : h * S.tol h + h ^ 2 * S.d2 + (1 / 2 : ℝ) ^ S.J * h * S.d1 ≤ 3 / S.L2 ^ 4
  chebyshev : 8 * (S.klBudgetExp c h) ^ 2 ≤ (ϑ / S.L2) ^ 2
  precision : ∀ j : Fin (S.J + 2),
    Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j * 2 ^ 2 * (12 * S.d2) ≤ klRetuneThr c

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- **The calibration of the forward KL program at the exponent `c ∈ [10⁻⁶, 1]` under `eq:schedule`.** -/
theorem klMarginsExp {c h ϑ : ℝ} (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hϑ : DirApproxV3KLFraction S ϑ) : DirApproxV3KLMarginsExp S c h ϑ := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hv1, hv2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hd1 : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  have htol1 := S.sched.retainedCal_one_le_tolerance hhi
  have htolD := S.sched.retainedCal_tolerance_le_d2 h
  exact { three_h := S.three_h_le_log_two hlo hhi
          scale_range := ⟨hv1, hv2⟩
          guards := ⟨by linarith, by linarith, by linarith⟩
          parameter_margin := S.forwardKL_parameter_margin hlo hhi
          chebyshev := S.klBudgetExp_chebyshev hc hc1 hlo hhi hϑ
          precision := fun j => S.klPrecisionExp_ok hc hc1 hlo hhi j }

end DirApproxSchedData

end SqrtDiffusion.Parameters
