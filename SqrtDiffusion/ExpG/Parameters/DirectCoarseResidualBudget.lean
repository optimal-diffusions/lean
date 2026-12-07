import SqrtDiffusion.Parameters.DirectCoarseResidualBudget
import SqrtDiffusion.Parameters.DirApproxSchedResidual
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseStartupResidual

/-! # The startup budgets of the direct coarse residual at the exponent `ϑ`

`Parameters/DirectCoarseResidualBudget.lean` and `Parameters/DirApproxSchedResidual.lean` (`startup_margins`) fix the exponent `1/32` through
`coarseStartupMeanConstant` and `eulerTiltCommonRadius (1/32)`.  Here the constants-only calibration is restated at `ϑ ∈ (0, 1/32]`
(`DirectCoarseResidualCalibrationExp ϑ`: the log constant also dominates `log (256 K_ϑ) + 3 log 2/2 + 3 + 2 C_{L2}` and `log (32/r_ϑ) + 2`,
`K_ϑ = coarseStartupMeanConstant ϑ`, `r_ϑ = eulerTiltCommonRadius ϑ`), the allocation lemmas are re-proved, and
`DirApproxSchedData.startup_margins_exp` gives the three startup margins at `ϑ` (`D = 16 d₁`, constant `1152/ϑ`).  The calibration at `ϑ` is a hypothesis
(a larger lower bound on `C_{L1}`, constants only); it implies the calibration at `1/32` (`toBase`). -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Parameters SqrtDiffusion.Posterior SqrtDiffusion.Algorithm.Execution

/-- The log constant of the calibration at the exponent `ϑ`. -/
def directCoarseResidualLogConstantExp (ϑ : ℝ) (c : Constants) : ℝ :=
  max (directCoarseResidualLogConstant c)
    (max (Real.log (256 * coarseStartupMeanConstant ϑ) + 3 * Real.log 2 / 2 + 3 + 2 * (c.CL2 : ℝ))
      (Real.log (32 / eulerTiltCommonRadius ϑ) + 2))

/-- `DirectCoarseResidualCalibration` at the exponent `ϑ`. -/
def DirectCoarseResidualCalibrationExp (ϑ : ℝ) (c : Constants) (Cstar : ℝ) : Prop :=
  CoarseTrajectoryCalibration c Cstar ∧
    directCoarseResidualLogConstantExp ϑ c + directCoarseResidualLogCoefficient c * Real.log c.CL1 ≤
      directCoarseResidualRate * c.C0 * c.CL1

theorem DirectCoarseResidualCalibrationExp.toBase {ϑ : ℝ} {c : Constants} {Cstar : ℝ}
    (h : DirectCoarseResidualCalibrationExp ϑ c Cstar) : DirectCoarseResidualCalibration c Cstar :=
  ⟨h.1, le_trans (by
    have := le_max_left (directCoarseResidualLogConstant c)
      (max (Real.log (256 * coarseStartupMeanConstant ϑ) + 3 * Real.log 2 / 2 + 3 + 2 * (c.CL2 : ℝ))
        (Real.log (32 / eulerTiltCommonRadius ϑ) + 2))
    unfold directCoarseResidualLogConstantExp
    linarith) h.2⟩

theorem coarseStartupMeanConstant_one_le {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1 / 32) :
    1 ≤ coarseStartupMeanConstant ϑ := by
  have hs : Real.sqrt ϑ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs0 := Real.sqrt_pos.2 hϑ
  unfold coarseStartupMeanConstant
  apply (le_div_iff₀ (by positivity : 0 < ϑ * Real.sqrt ϑ)).2
  nlinarith

section Residual

variable (p : Parameters.Common)

private theorem directResidual_log_allocationExp {ϑ Cstar C B r : ℝ}
    (hc : DirectCoarseResidualCalibrationExp ϑ p.constants Cstar) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hBcap : B ≤ directCoarseResidualLogCoefficient p.constants)
    (hA : C + B + r ≤ directCoarseResidualLogConstantExp ϑ p.constants) :
    C + B * Real.log p.L1 + r * p.L0 ≤ directCoarseResidualRate * (p.J : ℝ) := by
  have hlog : 0 ≤ Real.log p.constants.CL1 := Real.log_nonneg p.constants.one_le_CL1
  have hsmall : 0 ≤ C + B * Real.log p.constants.CL1 := by positivity
  have hL0 := p.one_lt_L0.le
  have hmul := mul_le_mul_of_nonneg_left p.directResidual_log_L1_le hB
  have hconst := mul_le_mul_of_nonneg_left hL0 hsmall
  have hcap := mul_le_mul_of_nonneg_right hBcap hlog
  have hfull : C + B + r + B * Real.log p.constants.CL1 ≤
      directCoarseResidualLogConstantExp ϑ p.constants +
        directCoarseResidualLogCoefficient p.constants * Real.log p.constants.CL1 := by linarith
  calc _ ≤ (C + B * Real.log p.constants.CL1) * p.L0 + (B + r) * p.L0 := by nlinarith
       _ = (C + B + r + B * Real.log p.constants.CL1) * p.L0 := by ring
       _ ≤ (directCoarseResidualLogConstantExp ϑ p.constants +
          directCoarseResidualLogCoefficient p.constants * Real.log p.constants.CL1) * p.L0 :=
          mul_le_mul_of_nonneg_right hfull p.L0_pos.le
       _ ≤ (directCoarseResidualRate * p.constants.C0 * p.constants.CL1) * p.L0 :=
          mul_le_mul_of_nonneg_right hc.2 p.L0_pos.le
       _ = directCoarseResidualRate * (p.constants.C0 * p.L1) := by rw [Parameters.Common.L1]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left p.J_bounds.1 directCoarseResidualRate_pos.le

theorem directResidual_startup_log_budgetExp {ϑ Cstar : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1 / 32)
    (hc : DirectCoarseResidualCalibrationExp ϑ p.constants Cstar) :
    Real.log (256 * coarseStartupMeanConstant ϑ) + 3 * Real.log p.d1 / 2 + 2 * Real.log p.L2 ≤
      Real.log 2 * (p.J : ℝ) := by
  let C := Real.log (256 * coarseStartupMeanConstant ϑ) + 3 * Real.log 2 / 2
  let B := (3 / 2 : ℝ) + 2 * (p.constants.CL2 : ℝ)
  have hK1 := coarseStartupMeanConstant_one_le hϑ hϑ1
  have hC : 0 ≤ C := by
    have h1 := Real.log_nonneg (show 1 ≤ 256 * coarseStartupMeanConstant ϑ by linarith)
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    dsimp [C]; positivity
  have hA : C + B + (3 / 2 : ℝ) ≤ directCoarseResidualLogConstantExp ϑ p.constants := by
    calc _ = Real.log (256 * coarseStartupMeanConstant ϑ) + 3 * Real.log 2 / 2 + 3 + 2 * (p.constants.CL2 : ℝ) := by
            dsimp [C, B]; ring
         _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
  have hb := directResidual_log_allocationExp p hc hC (show 0 ≤ B by dsimp [B]; positivity)
    (show B ≤ directCoarseResidualLogCoefficient p.constants by
      dsimp [B, directCoarseResidualLogCoefficient]; linarith) hA
  have hd := p.directResidual_log_d1_le
  calc _ ≤ C + B * Real.log p.L1 + (3 / 2 : ℝ) * p.L0 := by
            rw [Parameters.Common.L2, Real.log_pow]; dsimp [C, B]; nlinarith
       _ ≤ directCoarseResidualRate * (p.J : ℝ) := hb
       _ ≤ _ := mul_le_mul_of_nonneg_right directCoarseResidualRate_le_log_two (Nat.cast_nonneg _)

theorem directResidual_radius_log_budgetExp {ϑ Cstar : ℝ} (hϑ : 0 < ϑ)
    (hc : DirectCoarseResidualCalibrationExp ϑ p.constants Cstar) :
    Real.log (16 / eulerTiltCommonRadius ϑ) + Real.log p.d1 ≤ Real.log 2 * (p.J : ℝ) := by
  have hr := eulerTiltCommonRadius_pos hϑ
  have hr1 := eulerTiltCommonRadius_le_one ϑ
  let C := Real.log (32 / eulerTiltCommonRadius ϑ)
  have hC : 0 ≤ C := Real.log_nonneg ((le_div_iff₀ hr).mpr (by linarith))
  have hA : C + 1 + 1 ≤ directCoarseResidualLogConstantExp ϑ p.constants := by
    unfold directCoarseResidualLogConstantExp
    calc _ = Real.log (32 / eulerTiltCommonRadius ϑ) + 2 := by dsimp [C]; ring
         _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)
  have hb := directResidual_log_allocationExp p hc hC (by norm_num : (0 : ℝ) ≤ 1)
    (by unfold directCoarseResidualLogCoefficient
        have hn : (0 : ℝ) ≤ p.constants.CL2 := Nat.cast_nonneg _
        linarith) hA
  have he : Real.log (16 / eulerTiltCommonRadius ϑ) + Real.log 2 = C := by
    rw [← Real.log_mul (by positivity : (16 : ℝ) / eulerTiltCommonRadius ϑ ≠ 0)
      (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  calc _ ≤ C + 1 * Real.log p.L1 + 1 * p.L0 := by linarith [p.directResidual_log_d1_le]
       _ ≤ directCoarseResidualRate * (p.J : ℝ) := hb
       _ ≤ _ := mul_le_mul_of_nonneg_right directCoarseResidualRate_le_log_two (Nat.cast_nonneg _)

/-- Actual startup allocation at the exponent `ϑ`. -/
theorem directResidual_startup_budgetExp {ϑ Cstar : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1 / 32)
    (hc : DirectCoarseResidualCalibrationExp ϑ p.constants Cstar) :
    64 * coarseStartupMeanConstant ϑ * p.d1 * Real.sqrt p.d1 / (2 : ℝ) ^ p.J ≤ 1 / (4 * p.L2 ^ 2) := by
  have hd := p.d1_pos
  have hL := p.L2_pos
  have hC : 0 < coarseStartupMeanConstant ϑ := coarseStartupMeanConstant_pos hϑ
  have hnumpos : 0 < 256 * coarseStartupMeanConstant ϑ * p.d1 * Real.sqrt p.d1 * p.L2 ^ 2 := by positivity
  have hlog : Real.log (256 * coarseStartupMeanConstant ϑ * p.d1 * Real.sqrt p.d1 * p.L2 ^ 2) ≤
      Real.log ((2 : ℝ) ^ p.J) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_sqrt hd.le, Real.log_pow, Real.log_pow]
    nlinarith [directResidual_startup_log_budgetExp p hϑ hϑ1 hc]
  have hb := (Real.log_le_log_iff hnumpos (by positivity : 0 < (2 : ℝ) ^ p.J)).mp hlog
  apply (div_le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ p.J) (by positivity : 0 < 4 * p.L2 ^ 2)).2
  nlinarith

/-- The local posterior radius covers the whole actual startup interval, at the exponent `ϑ`. -/
theorem directResidual_radius_budgetExp {ϑ Cstar : ℝ} (hϑ : 0 < ϑ)
    (hc : DirectCoarseResidualCalibrationExp ϑ p.constants Cstar) :
    16 * p.d1 / (2 : ℝ) ^ p.J ≤ eulerTiltCommonRadius ϑ := by
  have hr := eulerTiltCommonRadius_pos hϑ
  have hd := p.d1_pos
  have hnumpos : 0 < (16 : ℝ) / eulerTiltCommonRadius ϑ * p.d1 := by positivity
  have hlog : Real.log ((16 : ℝ) / eulerTiltCommonRadius ϑ * p.d1) ≤ Real.log ((2 : ℝ) ^ p.J) := by
    rw [Real.log_mul (by positivity) (ne_of_gt hd), Real.log_pow]
    nlinarith [directResidual_radius_log_budgetExp p hϑ hc]
  have hb := (Real.log_le_log_iff hnumpos (by positivity : 0 < (2 : ℝ) ^ p.J)).mp hlog
  have he : (16 : ℝ) / eulerTiltCommonRadius ϑ * p.d1 = 16 * p.d1 / eulerTiltCommonRadius ϑ := by ring
  rw [he] at hb
  have hh := (div_le_iff₀ hr).mp hb
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ p.J)).2
  nlinarith

end Residual

end SqrtDiffusion.RhoJ.ExpG

namespace SqrtDiffusion.Parameters.DirApproxSchedData
open SqrtDiffusion.RhoJ.ExpG SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution
variable (S : DirApproxSchedData)

/-- **Startup margins at the exponent `ϑ`** (`ht`, `hΔ`, `hεstart` of `ExpG.dirRes_coarse_sound`, `D = 16 d₁`), from the calibration at `ϑ`. -/
theorem startup_margins_exp {ϑ h : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1 / 32)
    (hcal : DirectCoarseResidualCalibrationExp ϑ S.c S.X.Cstar) (hh : 0 < h) (hhi : h ≤ S.hC) :
    directCoarseStartup S.J h ≤ eulerTiltCommonRadius ϑ / (16 * S.d1) ∧
    (Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h ≤
      eulerTiltCommonRadius ϑ / Real.sqrt (16 * S.d1) ∧
    Real.exp (directCoarseStartup S.J h) * S.Ec h +
        coarseStartupMeanConstant ϑ * directCoarseStartup S.J h * (16 * S.d1) * Real.sqrt (16 * S.d1) +
      (1152 / ϑ) * ((Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h) * (16 * S.d1) ≤ S.eps h := by
  have hd1 := S.d1_pos
  have hd1' := S.sched.common.one_lt_d1
  have hh1 : h ≤ 1 := hhi.trans S.hC_le_one
  have hrad := directResidual_radius_budgetExp S.sched.common hϑ hcal
  have hstart := directResidual_startup_budgetExp S.sched.common hϑ hϑ1 hcal
  have hr0 := eulerTiltCommonRadius_pos hϑ
  have hr1 := eulerTiltCommonRadius_le_one ϑ
  have hrt := eulerTiltCommonRadius_le_time ϑ
  have h2J : (0 : ℝ) < 2 ^ S.J := by positivity
  have hτ : directCoarseStartup S.J h = h / 2 ^ S.J := rfl
  have hτ0 : 0 ≤ directCoarseStartup S.J h := by rw [hτ]; positivity
  have hT : directCoarseStartup S.J h * (16 * S.d1) ≤ eulerTiltCommonRadius ϑ := by
    have : directCoarseStartup S.J h * (16 * S.d1) ≤ 16 * S.d1 / 2 ^ S.J := by
      rw [hτ, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h2J]; nlinarith
    exact this.trans hrad
  have hτ1 : directCoarseStartup S.J h ≤ 1 := by nlinarith
  have hexp := exp_sub_one_le_three_mul hτ0 hτ1
  have hEc0 := S.Ec_nonneg h
  have hEcE := S.Ec_le_E hhi
  have hE := S.sched.retainedCal_E_le h
  have hbig := S.L2_ge_big
  have hε := S.sched.epsilon_pos h
  have hεl := S.sched.retainedCal_inv_sq_le_epsilon hhi
  have hEc : S.Ec h ≤ S.eps h / S.L2 := hEcE.trans hE
  have hEcε : S.Ec h ≤ S.eps h / 147460 := by
    refine hEc.trans ?_
    exact div_le_div_of_nonneg_left hε.le (by norm_num) hbig
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; exact hT
  · have h1 : (Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h ≤ 3 * directCoarseStartup S.J h * S.Ec h :=
      mul_le_mul_of_nonneg_right hexp hEc0
    have h2 : 3 * directCoarseStartup S.J h * S.Ec h ≤ 3 * (1 / (16 * S.d1) * eulerTiltCommonRadius ϑ) * S.Ec h := by
      have : directCoarseStartup S.J h ≤ 1 / (16 * S.d1) * eulerTiltCommonRadius ϑ := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hT
      exact mul_le_mul_of_nonneg_right (by linarith) hEc0
    have hE1 : S.Ec h ≤ Real.sqrt S.d1 := by
      have : S.E h ≤ Real.sqrt S.d1 := by
        have h3 := S.sched.retainedCal_E_le_sqrt_d2_div_L2 h
        have h4 : Real.sqrt (S.d2 / S.L2) = Real.sqrt S.d1 := by
          congr 1
          show S.sched.common.d2 / S.sched.common.L2 = S.sched.common.d1
          show S.sched.common.L2 * S.sched.common.d1 / S.sched.common.L2 = S.sched.common.d1
          field_simp
        rw [← h4]; exact h3
      exact hEcE.trans this
    have hsq : Real.sqrt (16 * S.d1) = 4 * Real.sqrt S.d1 := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hsd : Real.sqrt S.d1 * Real.sqrt S.d1 = S.d1 := Real.mul_self_sqrt hd1.le
    have hq0 : 0 < Real.sqrt S.d1 := Real.sqrt_pos.2 hd1
    rw [le_div_iff₀ (by positivity)]
    have h3 : (Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h * (4 * Real.sqrt S.d1) ≤
        (3 * directCoarseStartup S.J h * Real.sqrt S.d1) * (4 * Real.sqrt S.d1) := by
      apply mul_le_mul _ le_rfl (by positivity) (by positivity)
      calc (Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h ≤ 3 * directCoarseStartup S.J h * S.Ec h :=
            mul_le_mul_of_nonneg_right hexp hEc0
        _ ≤ 3 * directCoarseStartup S.J h * Real.sqrt S.d1 := mul_le_mul_of_nonneg_left hE1 (by positivity)
    have h4 : (3 * directCoarseStartup S.J h * Real.sqrt S.d1) * (4 * Real.sqrt S.d1) =
        12 * (directCoarseStartup S.J h * S.d1) := by
      calc _ = 12 * directCoarseStartup S.J h * (Real.sqrt S.d1 * Real.sqrt S.d1) := by ring
        _ = _ := by rw [hsd]; ring
    have h5 : 0 ≤ directCoarseStartup S.J h * S.d1 := by positivity
    nlinarith
  · -- hεstart
    set τ := directCoarseStartup S.J h with hτdef
    have hsq : Real.sqrt (16 * S.d1) = 4 * Real.sqrt S.d1 := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have t1 : Real.exp τ * S.Ec h ≤ 3 * S.Ec h := by
      have : Real.exp τ ≤ 3 := by
        have := Real.exp_le_exp.2 hτ1
        linarith [Real.exp_one_lt_d9]
      exact mul_le_mul_of_nonneg_right this hEc0
    have t3 : (1152 / ϑ) * ((Real.exp τ - 1) * S.Ec h) * (16 * S.d1) ≤ 3 / 2 * S.Ec h := by
      have h1 : (Real.exp τ - 1) * S.Ec h ≤ 3 * τ * S.Ec h := mul_le_mul_of_nonneg_right hexp hEc0
      have h2 : (1152 / ϑ) * ((Real.exp τ - 1) * S.Ec h) * (16 * S.d1) ≤
          (1152 / ϑ) * (3 * τ * S.Ec h) * (16 * S.d1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      have h3 : (1152 / ϑ) * (3 * τ * S.Ec h) * (16 * S.d1) = (3456 / ϑ) * (τ * (16 * S.d1)) * S.Ec h := by ring
      have h4 : (3456 / ϑ) * (τ * (16 * S.d1)) * S.Ec h ≤ (3456 / ϑ) * (ϑ / 2304) * S.Ec h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT.trans hrt) (by positivity)) hEc0
      have h5 : (3456 / ϑ) * (ϑ / 2304) * S.Ec h = 3 / 2 * S.Ec h := by field_simp; ring
      linarith
    have t2 : coarseStartupMeanConstant ϑ * τ * (16 * S.d1) * Real.sqrt (16 * S.d1) ≤ S.eps h / 4 := by
      have hsb : 64 * coarseStartupMeanConstant ϑ * S.d1 * Real.sqrt S.d1 / 2 ^ S.J ≤ 1 / (4 * S.L2 ^ 2) := hstart
      have e : coarseStartupMeanConstant ϑ * τ * (16 * S.d1) * Real.sqrt (16 * S.d1) =
          h * (64 * coarseStartupMeanConstant ϑ * S.d1 * Real.sqrt S.d1 / 2 ^ S.J) := by
        rw [hsq, hτdef]; unfold directCoarseStartup; field_simp; ring
      rw [e]
      have hnn : 0 ≤ 64 * coarseStartupMeanConstant ϑ * S.d1 * Real.sqrt S.d1 / 2 ^ S.J := by
        have := coarseStartupMeanConstant_pos hϑ; positivity
      have h5 : h * (64 * coarseStartupMeanConstant ϑ * S.d1 * Real.sqrt S.d1 / 2 ^ S.J) ≤
          1 * (1 / (4 * S.L2 ^ 2)) := mul_le_mul hh1 hsb hnn zero_le_one
      have h6 : 1 / (4 * S.L2 ^ 2) ≤ S.eps h / 4 := by
        have : 1 / S.L2 ^ 2 ≤ S.eps h := hεl
        have e2 : 1 / (4 * S.L2 ^ 2) = (1 / S.L2 ^ 2) / 4 := by field_simp
        rw [e2]; linarith
      linarith
    have : (3 + 3 / 2) * S.Ec h ≤ 3 / 4 * S.eps h := by
      have : (9 / 2) * S.Ec h ≤ (9 / 2) * (S.eps h / 147460) := mul_le_mul_of_nonneg_left hEcε (by norm_num)
      nlinarith
    linarith


end SqrtDiffusion.Parameters.DirApproxSchedData
