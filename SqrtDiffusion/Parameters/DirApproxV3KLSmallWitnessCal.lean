import SqrtDiffusion.Parameters.DirApproxSchedPrecision
import SqrtDiffusion.ExpG.Parameters.DirectCoarseResidualBudget

/-! # The startup calibration at the exponent `ϑ ∈ [10⁻⁶, 1/32]` from the calibration of the schedule

`docs/implementation/T5-v3-small-witness.md`, Section 1.  `DirectCoarseResidualCalibrationExp ϑ c Cstar` (`ExpG.Parameters.DirectCoarseResidualBudget`) asks the log constant of the
calibration of `C_{L1}` to dominate, besides `directCoarseResidualLogConstant`, the two numbers `log(256 K_ϑ) + 3 log 2/2 + 3 + 2 C_{L2}` and `log(32/r_ϑ) + 2`
(`K_ϑ = 3456/(ϑ√ϑ)`, `r_ϑ = eulerTiltCommonRadius ϑ ≥ ϑ/2304`).  The calibration of every `DirApproxSchedData` already contains `C_{L1} ≥ 2 B(C_*)(C_0+1)³ ≥ 1.6·10⁹`
(`CoarseTrajectoryCalibration`) and `64 C_{L2}² ≤ C_{L1}` (`DirApproxExtra`); with these the two new numbers are absorbed by the huge slack of the budget
`A + B log x ≤ rate·C_0·x` (`x = C_{L1}`, `rate ≥ 1/26`).  Hence `sched_hcalExp`: **no raised constants are needed**; the statement is generic in the schedule. -/

noncomputable section
namespace SqrtDiffusion.Parameters
open SqrtDiffusion.RhoJ.ExpG SqrtDiffusion.Posterior

theorem coarseTrajectoryB_ge_hundred_million {Cstar : ℝ} (hC : 0 ≤ Cstar) :
    (100000000 : ℝ) ≤ coarseTrajectoryB Cstar := by
  have hq := trajKLThreshold_pos
  have ha := coarseTrajectoryA_pos
  unfold coarseTrajectoryB coarseTrajectoryE
  have h1 : 0 ≤ 16 / trajKLThreshold := by positivity
  have h2 : 0 ≤ 3 * Real.sqrt 3 * coarseTrajectoryA * Cstar := by positivity
  have h3 : 0 ≤ coarseTrajectoryA ^ 2 * Cstar ^ 2 := by positivity
  nlinarith

theorem directCoarseResidualRate_ge : (1 : ℝ) / 26 ≤ directCoarseResidualRate := by
  unfold directCoarseResidualRate
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 26 / 25 by norm_num)
  have e : (1 : ℝ) - (26 / 25)⁻¹ = 1 / 26 := by norm_num
  linarith

/-- The elementary comparison behind the slack: `A + 2 q + (7/2 + 2 q)·4w ≤ w⁴/26` for `w ≥ 100`, `0 ≤ q ≤ w²/8`, `A ≤ 40`. -/
theorem smallWitness_budget_aux {w q A : ℝ} (hw : 100 ≤ w) (_hq0 : 0 ≤ q) (hq : q ≤ w ^ 2 / 8) (hA : A ≤ 40) :
    A + 2 * q + (7 / 2 + 2 * q) * (4 * w) ≤ w ^ 4 / 26 := by
  have hw0 : 0 ≤ w := by linarith
  have h1 : 2 * q * (4 * w) ≤ w ^ 3 := by
    have : 2 * q * (4 * w) ≤ 2 * (w ^ 2 / 8) * (4 * w) := by gcongr
    nlinarith
  have h2 : 40 + w ^ 2 / 4 + 14 * w ≤ w ^ 3 := by nlinarith [sq_nonneg w, mul_nonneg hw0 hw0]
  have h3 : 2 * w ^ 3 ≤ w ^ 4 / 26 := by
    have : 52 * w ^ 3 ≤ w ^ 3 * w := by
      have := mul_le_mul_of_nonneg_left (show (52 : ℝ) ≤ w by linarith) (pow_nonneg hw0 3)
      linarith
    nlinarith [this]
  nlinarith [h1, h2, h3]

/-- `log x ≤ 4 w` for `w = x^{1/4}`. -/
theorem log_le_four_root {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hw : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.2 hy
  have h1 := Real.log_le_sub_one_of_pos hw
  rw [Real.log_sqrt hy.le, Real.log_sqrt hx.le] at h1
  linarith

private theorem log_numeric_35 : Real.log (10 ^ 15 : ℝ) ≤ 35 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h3 : Real.exp 35 = Real.exp 1 ^ 35 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h5 : (2.7 : ℝ) ^ 35 ≤ Real.exp 1 ^ 35 := pow_le_pow_left₀ (by norm_num) h4 35
  rw [h3]; norm_num at h5 ⊢; linarith

private theorem log_numeric_26 : Real.log (10 ^ 11 : ℝ) ≤ 26 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h3 : Real.exp 26 = Real.exp 1 ^ 26 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h5 : (2.7 : ℝ) ^ 26 ≤ Real.exp 1 ^ 26 := pow_le_pow_left₀ (by norm_num) h4 26
  rw [h3]; norm_num at h5 ⊢; linarith

theorem eulerTiltCommonRadius_ge_div {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ ≤ 1) : ϑ / 2304 ≤ eulerTiltCommonRadius ϑ := by
  unfold eulerTiltCommonRadius
  have hs : Real.sqrt ϑ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
  have hs0 := Real.sqrt_pos.2 h0
  have hsq : Real.sqrt ϑ * Real.sqrt ϑ = ϑ := Real.mul_self_sqrt h0.le
  refine le_min (by linarith) (le_min le_rfl ?_)
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

/-- **The calibration at `ϑ ∈ [10⁻⁶, 1/32]` for every calibrated schedule.** -/
theorem sched_hcalExp (S : DirApproxSchedData) {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32) :
    DirectCoarseResidualCalibrationExp ϑ S.c S.X.Cstar := by
  obtain ⟨-, hcoarse, -, hextra⟩ := S.cal
  have hϑ : 0 < ϑ := lt_of_lt_of_le (by norm_num) h0
  refine ⟨hcoarse.1, ?_⟩
  -- the size of `x = C_{L1}`
  have hC0 : 1 ≤ S.c.C0 := S.c.one_le_C0
  have hxB : 2 * coarseTrajectoryB S.X.Cstar * (S.c.C0 + 1) ^ 3 ≤ S.c.CL1 := hcoarse.1.2.2
  have hB := coarseTrajectoryB_ge_hundred_million (Cstar := S.X.Cstar) (by linarith [S.X.Cstar_ge])
  have hC3 : (8 : ℝ) ≤ (S.c.C0 + 1) ^ 3 := by nlinarith [sq_nonneg (S.c.C0 + 1)]
  have hx : (1000000000 : ℝ) ≤ S.c.CL1 := by nlinarith
  have hx0 : 0 < S.c.CL1 := by linarith
  set x := S.c.CL1 with hxdef
  set w := Real.sqrt (Real.sqrt x) with hwdef
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hw0 : 0 < w := Real.sqrt_pos.2 hy
  have hw2 : w ^ 2 = Real.sqrt x := Real.sq_sqrt hy.le
  have hy2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hw4 : w ^ 4 = x := by
    have : w ^ 4 = (w ^ 2) ^ 2 := by ring
    rw [this, hw2, hy2]
  have hw100 : 100 ≤ w := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have : w ^ 4 < 100 ^ 4 := by gcongr
    rw [hw4] at this
    norm_num at this
    linarith
  -- `q = C_{L2}`
  set q : ℝ := (S.c.CL2 : ℝ) with hqdef
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hq : q ≤ w ^ 2 / 8 := by
    have h64 : 64 * q ^ 2 ≤ x := hextra.1
    have : 8 * q ≤ Real.sqrt x := by
      calc 8 * q = Real.sqrt ((8 * q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by nlinarith)
    rw [hw2]; linarith
  have hlog : Real.log x ≤ 4 * w := log_le_four_root hx0
  have hrate := directCoarseResidualRate_ge
  have hθx : x / 26 ≤ directCoarseResidualRate * S.c.C0 * x := by
    have : (1 : ℝ) / 26 * 1 ≤ directCoarseResidualRate * S.c.C0 := by
      apply mul_le_mul hrate hC0 (by norm_num) (by linarith [directCoarseResidualRate_pos])
    nlinarith
  have hB' : 0 ≤ directCoarseResidualLogCoefficient S.c := directCoarseResidualLogCoefficient_nonneg _
  have hBlog : directCoarseResidualLogCoefficient S.c * Real.log x ≤ (7 / 2 + 2 * q) * (4 * w) := by
    unfold directCoarseResidualLogCoefficient
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hfin : ∀ A : ℝ, A ≤ 40 → A + 2 * q + (7 / 2 + 2 * q) * (4 * w) ≤ directCoarseResidualRate * S.c.C0 * x := by
    intro A hA
    have := smallWitness_budget_aux hw100 hq0 hq hA
    rw [hw4] at this
    linarith
  -- the three max terms
  unfold directCoarseResidualLogConstantExp
  simp only [← max_add_add_right, max_le_iff]
  refine ⟨hcoarse.2, ?_, ?_⟩
  · -- `log (256 K_ϑ) + 3 log 2 / 2 + 3 + 2 q`
    have hs : Real.sqrt ϑ ≥ 1 / 1000 := by
      rw [ge_iff_le]
      calc (1 : ℝ) / 1000 = Real.sqrt ((1 / 1000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ϑ := Real.sqrt_le_sqrt (by nlinarith)
    have hK : coarseStartupMeanConstant ϑ ≤ 3456 / (1 / 10 ^ 6 * (1 / 1000)) := by
      unfold coarseStartupMeanConstant
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul h0 hs (by norm_num) hϑ.le
    have hK0 := coarseStartupMeanConstant_pos hϑ
    have hl : Real.log (256 * coarseStartupMeanConstant ϑ) ≤ 35 := by
      refine (Real.log_le_log (by positivity) ?_).trans log_numeric_35
      refine (mul_le_mul_of_nonneg_left hK (by norm_num)).trans ?_
      norm_num
    have hl2 : 3 * Real.log 2 / 2 ≤ 1.05 := by
      have := Real.log_two_lt_d9; linarith
    have := hfin (Real.log (256 * coarseStartupMeanConstant ϑ) + 3 * Real.log 2 / 2 + 3) (by linarith)
    linarith
  · -- `log (32/r_ϑ) + 2`
    have hr := eulerTiltCommonRadius_ge_div hϑ (by linarith)
    have hr0 : 0 < ϑ / 2304 := by positivity
    have hl : Real.log (32 / eulerTiltCommonRadius ϑ) ≤ 26 := by
      have hpos : 0 < eulerTiltCommonRadius ϑ := lt_of_lt_of_le hr0 hr
      refine (Real.log_le_log (by positivity) ?_).trans log_numeric_26
      calc 32 / eulerTiltCommonRadius ϑ ≤ 32 / (ϑ / 2304) := div_le_div_of_nonneg_left (by norm_num) hr0 hr
        _ ≤ 32 / (1 / 10 ^ 6 / 2304) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact div_le_div_of_nonneg_right h0 (by norm_num)
        _ ≤ 10 ^ 11 := by norm_num
    have := hfin (Real.log (32 / eulerTiltCommonRadius ϑ) + 2) (by linarith)
    linarith

end SqrtDiffusion.Parameters
