import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExcDef

/-!
# `prop:first-exception` for the approximate-score coarse step: the margin of the false rejection of the forward KL test

`docs/implementation/T5-v3-firstexc.md`.  `hmargin_sched` is the probability-package margin `Upper + δ + η ≤ κ_mix ℓ_mix` at `c₀' = 0`.  The false rejection of the forward KL test
(`dirKLKLRejFlag` at `c₀' = 1/(8𝔏₂)`, the value of the completeness theorem `dirKLPred_completeness_nodes`) needs the margin `2 c₀' + Upper + δ + η ≤ κ_mix ℓ_mix` of
`dirKL_klRej_measure_le`; `hmargin_sched_rej` proves it under the schedule calibration `κ_mix ≥ 1/4 + c_rep + 8/𝔏₁` (`DirKLSchedCal.κmix_lower`; for example `κ_mix = 1`).
-/

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
namespace SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox

section KLCal

variable {S : DirApproxSchedData} {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include hlo hhi

/-- **The margin of the false rejection of the forward KL test**: `2 c₀' + Upper + δ + η ≤ κ_mix ℓ_mix` at `c₀' = 1/(8 𝔏₂)` and
`(κ, K₀, d₁') = (1/32, 16 d₁, E_c²)` (`hmargin_sched` with the additional room `1/(4𝔏₂) ≤ (κ_mix - 4/𝔏₁)/𝔏₂`, i.e. `κ_mix ≥ 1/4 + c_rep + 4/𝔏₁`, `η = c_rep/𝔏₂`). -/
theorem hmargin_sched_rej (G : DirKLSchedCal S) :
    2 * (1 / (8 * S.L2)) + Tests.klDyadicUpper (klSched S h).κ (klSched S h).K0 (klSched S h).d1 h (schedParams S h).J + ((klSched S h).δ + (klSched S h).η) ≤ (schedParams S h).κmix * (schedParams S h).ℓmix := by
  have hL1 := S.L1_ge
  have hL2 := S.L2_pos
  have hL2h := L2_huge S
  have hd1 : (1 : ℝ) ≤ S.d1 := S.sched.common.one_lt_d1.le
  have hh : 0 < h := h_pos hlo hhi
  have hh1 : h ≤ 1 := hC_le_one hhi
  have hcal := sched_hcalExp S (ϑ := 1 / 32) (by norm_num) le_rfl
  have hstart := SqrtDiffusion.RhoJ.ExpG.directResidual_startup_budgetExp S.sched.common (by norm_num : (0:ℝ) < 1 / 32) le_rfl hcal
  have hK1 := SqrtDiffusion.RhoJ.ExpG.coarseStartupMeanConstant_one_le (by norm_num : (0:ℝ) < 1 / 32) le_rfl
  have hsd : 1 ≤ Real.sqrt S.d1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hd1
  have h2J : (0 : ℝ) < 2 ^ S.J := by positivity
  -- `d₁ / 2^J ≤ 1/(256 𝔏₂²)`
  have hJ : S.d1 / 2 ^ S.J ≤ 1 / (256 * S.L2 ^ 2) := by
    have h0 : 64 * 1 * S.d1 * 1 / 2 ^ S.J ≤ 64 * SqrtDiffusion.RhoJ.ExpG.coarseStartupMeanConstant (1 / 32) * S.d1 *
        Real.sqrt S.d1 / 2 ^ S.J := by
      apply div_le_div_of_nonneg_right _ h2J.le
      have : 64 * (1:ℝ) * S.d1 * 1 ≤ 64 * SqrtDiffusion.RhoJ.ExpG.coarseStartupMeanConstant (1 / 32) * S.d1 * Real.sqrt S.d1 := by
        have h3 : 0 ≤ 64 * S.d1 := by positivity
        calc 64 * (1:ℝ) * S.d1 * 1 = 64 * S.d1 * 1 * 1 := by ring
          _ ≤ 64 * S.d1 * SqrtDiffusion.RhoJ.ExpG.coarseStartupMeanConstant (1 / 32) * Real.sqrt S.d1 := by
              have := mul_le_mul hK1 hsd (by norm_num) (by linarith)
              nlinarith [mul_le_mul_of_nonneg_left this h3]
          _ = _ := by ring
      exact this
    have h1 : 64 * 1 * S.d1 * 1 / 2 ^ S.J ≤ 1 / (4 * S.L2 ^ 2) := h0.trans hstart
    have e : 64 * 1 * S.d1 * 1 / 2 ^ S.J = 64 * (S.d1 / 2 ^ S.J) := by ring
    rw [e] at h1
    have e2 : 1 / (4 * S.L2 ^ 2) = 64 * (1 / (256 * S.L2 ^ 2)) := by field_simp; norm_num
    rw [e2] at h1
    linarith
  show 2 * (1 / (8 * S.L2)) + Tests.klDyadicUpper (1 / 32) (16 * S.d1) (S.Ec h ^ 2) h S.J + ((1 / S.L1) / S.L2 + dirKLRepConst / S.L2) ≤
    S.X.κmix * (1 / S.L2)
  have hK := klDyadicK_le hlo hhi
  have hK0 := klDyadicK_nonneg hlo hhi
  have hE := Ec_sq_le_d1 hlo hhi
  have hEc0 : 0 ≤ S.Ec h ^ 2 := by positivity
  unfold Tests.klDyadicUpper
  have hh2 : h ^ 2 * S.d1 ≤ 1 / S.L2 ^ 7 := by
    have h2 := S.sched.retainedCal_h_sq_mul_d2_le hh.le hhi
    have hd12 : S.d1 ≤ S.d2 := by rw [S.d2_eq]; nlinarith
    have : h ^ 2 * S.d1 ≤ h ^ 2 * S.d2 := mul_le_mul_of_nonneg_left hd12 (by positivity)
    refine (this.trans h2).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hL7 : S.L2 ^ 2 ≤ S.L2 ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- first term
  have t1 : 54 * h ^ 2 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec h ^ 2) ≤ 54 * (385 * 17 * 1536 + 1) * (1 / S.L2 ^ 7) := by
    calc 54 * h ^ 2 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec h ^ 2)
        ≤ 54 * h ^ 2 * ((385 * 17 * 1536 + 1) * S.d1) := by gcongr
      _ = 54 * (385 * 17 * 1536 + 1) * (h ^ 2 * S.d1) := by ring
      _ ≤ _ := by gcongr
  -- second term
  have hhalf : ((1 : ℝ) / 2) ^ S.J = 1 / 2 ^ S.J := by rw [one_div_pow]
  have t2 : ((1 : ℝ) / 2) ^ S.J * h * (6 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec h ^ 2) +
      9 * (2 * (16 * S.d1) / (1 / 32) + 2 * S.Ec h ^ 2)) ≤ 1e8 / (256 * S.L2 ^ 2) := by
    have hin : 6 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec h ^ 2) + 9 * (2 * (16 * S.d1) / (1 / 32) + 2 * S.Ec h ^ 2) ≤ 1e8 * S.d1 := by
      have e : 2 * (16 * S.d1) / (1 / 32) = 1024 * S.d1 := by ring
      rw [e]
      nlinarith
    have hin0 : 0 ≤ 6 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec h ^ 2) + 9 * (2 * (16 * S.d1) / (1 / 32) + 2 * S.Ec h ^ 2) := by
      have := S.d1_pos; positivity
    rw [hhalf]
    have hp : 0 ≤ 1 / (2 : ℝ) ^ S.J := by positivity
    calc 1 / (2 : ℝ) ^ S.J * h * (6 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec h ^ 2) +
          9 * (2 * (16 * S.d1) / (1 / 32) + 2 * S.Ec h ^ 2))
        ≤ 1 / (2 : ℝ) ^ S.J * 1 * (1e8 * S.d1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hh1 hp) hin hin0 (by positivity)
      _ = 1e8 * (S.d1 / 2 ^ S.J) := by ring
      _ ≤ 1e8 * (1 / (256 * S.L2 ^ 2)) := by gcongr
      _ = 1e8 / (256 * S.L2 ^ 2) := by ring
  have hL1p := S.L1_pos
  have hMb := hM_big S
  have hL1L2 : S.L1 ≤ S.L2 := by nlinarith
  have hu : 0 < 1 / (S.L1 * S.L2) := by positivity
  have hA : 54 * (385 * 17 * 1536 + 1) * (1 / S.L2 ^ 7) ≤ 1 / (S.L1 * S.L2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (10 : ℝ) ^ 100 ≤ S.L2 ^ 5 := by
      have : S.L2 ≤ S.L2 ^ 5 := pow_ge_self S.L2 (by linarith) 5 (by norm_num)
      linarith
    have e : S.L2 ^ 7 = S.L2 ^ 2 * S.L2 ^ 5 := by ring
    have h2 : S.L1 * S.L2 ≤ S.L2 ^ 2 := by nlinarith
    have h3 : (54 * (385 * 17 * 1536 + 1) : ℝ) * (S.L1 * S.L2) ≤ 54 * (385 * 17 * 1536 + 1) * S.L2 ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h4 : (54 * (385 * 17 * 1536 + 1) : ℝ) * S.L2 ^ 2 ≤ 1 * S.L2 ^ 7 := by
      rw [e]
      have : (54 * (385 * 17 * 1536 + 1) : ℝ) ≤ S.L2 ^ 5 := le_trans (by norm_num) h5
      nlinarith [sq_nonneg S.L2]
    linarith
  have hB' : 1e8 / (256 * S.L2 ^ 2) ≤ 1 / (S.L1 * S.L2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1e8 * S.L1 ≤ 256 * S.L2 := by nlinarith
    nlinarith
  have hC' : (1 / S.L1) / S.L2 = 1 / (S.L1 * S.L2) := by
    field_simp
  have hk : 2 * (1 / (8 * S.L2)) + 3 * (1 / (S.L1 * S.L2)) + dirKLRepConst / S.L2 ≤ S.X.κmix * (1 / S.L2) := by
    have h8 := G.κmix_lower
    have e : 2 * (1 / (8 * S.L2)) + 3 * (1 / (S.L1 * S.L2)) + dirKLRepConst / S.L2 = (1 / 4 + 3 / S.L1 + dirKLRepConst) * (1 / S.L2) := by field_simp; ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 3 / S.L1 ≤ 8 / S.L1 := div_le_div_of_nonneg_right (by norm_num) hL1p.le
    linarith
  linarith

end KLCal

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
