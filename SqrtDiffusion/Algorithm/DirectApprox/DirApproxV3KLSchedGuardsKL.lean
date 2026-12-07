import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsMom

/-! # Scalar guards of the v3 KL assembly for a general schedule: the forward KL stage

`docs/implementation/T5-v3-sched-guards.md`.  For every `S : DirApproxSchedData` and every `h_f ≤ h ≤ h_c`:

* `klSched S h = schedKLParamsExp S h (1/131) (1/𝔏₁) (1/32) (16 d₁) (E_c²)` with the median tolerance replaced by `η = c_rep/𝔏₂` (`dirKLRepConst`, an absolute constant; `δ = 1/(𝔏₁𝔏₂)`) (the retuned forward KL parameters: `c₀ = 1/131`, `κ = 1/32`, `K₀ = 16 d₁`, raw cache accuracy `E_c²`);
* `klSched_guards` (`DirKLKLGuards S h`), `hk0_sched` (`k₀ ≤ j₀`), `klSched_k0_nonneg`;
* `hmargin_sched`: the margin `Upper + δ + η ≤ κ_mix ℓ_mix` of the probability package at `c₀' = 0` (needs `κ_mix ≥ 1/4 + c_rep + 8/𝔏₁`, `DirKLSchedCal`).

General-schedule versions of the corresponding lemmas of `DirApproxV3KLSmallWitness`. -/

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
namespace SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox

/-- The retuned forward KL parameters of the schedule. -/
def klSched (S : DirApproxSchedData) (h : ℝ) : DirKLKLParams :=
  { schedKLParamsExp S h (1 / 131) (1 / S.L1) (1 / 32) (16 * S.d1) (S.Ec h ^ 2) with η := dirKLRepConst / S.L2 }

theorem hC_le_one {S : DirApproxSchedData} {h : ℝ} (hhi : h ≤ S.hC) : h ≤ 1 := hhi.trans S.hC_le_one

theorem fmc32 : Posterior.forwardMomentsConst (1/32 : ℝ) = 385 := by
  unfold Posterior.forwardMomentsConst Posterior.forwardMomentsStartConst Posterior.forwardMomentsStartExp
  have hs : Real.sqrt 16384 = 128 := by
    rw [show (16384:ℝ) = 128 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have e1 : max 2 (4 / (1/32 : ℝ)) = 128 := by norm_num [max_def]
  have e2 : min ((1/32 : ℝ) / 4) 1 = 1 / 128 := by norm_num [min_def]
  rw [e1, e2]
  have e3 : (128 : ℝ) / (1 / 128) = 16384 := by norm_num
  rw [e3, hs]
  norm_num [max_def]

theorem fme32 : Posterior.forwardMomentsExp (1/32 : ℝ) = 1/1536 := by
  unfold Posterior.forwardMomentsExp Posterior.forwardMomentsStartExp
  norm_num [max_def, min_def]


section KL

variable {S : DirApproxSchedData} {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include hlo hhi

/-- The quadrature error `K_H` of the dyadic certificate at `(κ, K₀, d₁') = (1/32, 16 d₁, E_c²)` is at most `(385·17·1536 + 1) d₁`. -/
theorem klDyadicK_le : Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec h ^ 2) ≤ (385 * 17 * 1536 + 1) * S.d1 := by
  unfold Tests.klDyadicK
  rw [fmc32, fme32]
  have hE := Ec_sq_le_d1 hlo hhi
  have : 385 * (16 * S.d1 + S.Ec h ^ 2) / (1 / 1536) = 385 * 1536 * (16 * S.d1 + S.Ec h ^ 2) := by field_simp
  rw [this]; nlinarith

theorem klDyadicK_nonneg : 0 ≤ Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec h ^ 2) := by
  unfold Tests.klDyadicK
  rw [fmc32, fme32]
  have := S.d1_pos
  positivity


theorem fraction_L1 : DirApproxV3KLFraction S (1 / S.L1) :=
  ⟨by have := S.L1_pos; positivity, by have := S.L1_pos; field_simp; exact le_refl _⟩

theorem klSched_guards : DirKLKLGuards S h (klSched S h) :=
  have g := schedKLGuardsExp S hlo hhi (c := 1 / 131) (ϑ := 1 / S.L1) (κ := 1 / 32) (K0 := 16 * S.d1) (d1 := S.Ec h ^ 2)
    (by norm_num) (by norm_num) (fraction_L1 hlo hhi) (by norm_num)
    (by have := S.d1_pos; positivity) (by have := S.L2_ge_big; linarith)
  ⟨g.hκ, g.hK0, g.h3κ, g.hc0, g.hD, g.hrate, g.hK0', g.hL, g.hLD, g.hδ, g.hB⟩

theorem klSched_eta : (klSched S h).η = dirKLRepConst / S.L2 := rfl

theorem klSched_delta : (klSched S h).δ = (1 / S.L1) / S.L2 := rfl

theorem hk0_sched : (klSched S h).k0 (schedParams S h) h ≤ S.j0 h := by
  unfold DirKLKLParams.k0 DirApproxSchedData.j0
  have hL1 := S.L1_ge
  have hL2 := S.L2_pos
  have hL2b := S.L2_ge_big
  have hh : 0 < h := h_pos hlo hhi
  have hd1 : (1 : ℝ) ≤ S.d1 := S.sched.common.one_lt_d1.le
  have hB : 0 ≤ Real.exp 1 * Tests.mixedTimeSourceBudget h S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol h) := by
    have h2 := S.L1_pos
    have h5 : 0 < S.tol h := S.sched.tolerance_pos h
    have h6 := S.d2_pos
    unfold Tests.mixedTimeSourceBudget
    positivity
  have e1 : (schedParams S h).κmix * (schedParams S h).ℓmix = S.X.κmix * (1 / S.L2) := rfl
  have hlow : Tests.klDyadicLower (klSched S h).κ (klSched S h).K0 (klSched S h).d1 h ≤ 1 / (8 * S.L2) := by
    show Tests.klDyadicLower (1/32) (16 * S.d1) (S.Ec h ^ 2) h ≤ 1 / (8 * S.L2)
    unfold Tests.klDyadicLower
    have hK := klDyadicK_le hlo hhi
    have hh2 : h ^ 2 * S.d1 ≤ 1 / S.L2 ^ 7 := by
      have h2 := S.sched.retainedCal_h_sq_mul_d2_le hh.le hhi
      have hd12 : S.d1 ≤ S.d2 := by rw [S.d2_eq]; nlinarith
      have : h ^ 2 * S.d1 ≤ h ^ 2 * S.d2 := mul_le_mul_of_nonneg_left hd12 (by positivity)
      refine (this.trans h2).trans ?_
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc 18 * h ^ 2 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec h ^ 2)
        ≤ 18 * h ^ 2 * ((385 * 17 * 1536 + 1) * S.d1) := by gcongr
      _ = 18 * (385 * 17 * 1536 + 1) * (h ^ 2 * S.d1) := by ring
      _ ≤ 18 * (385 * 17 * 1536 + 1) * (1 / S.L2 ^ 7) := by gcongr
      _ ≤ 1 / (8 * S.L2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h6 : (147460 : ℝ) ^ 6 ≤ S.L2 ^ 6 := pow_le_pow_left₀ (by norm_num) hL2b 6
        have : 18 * (385 * 17 * 1536 + 1) * (8 * S.L2) ≤ S.L2 ^ 7 := by
          have e : S.L2 ^ 7 = S.L2 * S.L2 ^ 6 := by ring
          rw [e]
          have : (18 * (385 * 17 * 1536 + 1) * 8 : ℝ) ≤ S.L2 ^ 6 := by
            refine le_trans ?_ h6; norm_num
          nlinarith
        linarith
  have e2 : (klSched S h).η = dirKLRepConst / S.L2 := rfl
  have e3 : (klSched S h).δ = (1 / S.L1) / S.L2 := rfl
  have hhh : dirKLRepConst / S.L2 + (1 / S.L1) / S.L2 ≤ 1 / (8 * S.L2) := by
    rw [← add_div, div_le_div_iff₀ hL2 (by positivity)]
    have : 1 / S.L1 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hr := dirKLRepConst_le
    nlinarith
  have e4 : 1 / (8 * S.L2) + 1 / (8 * S.L2) = 1 / (4 * S.L2) := by field_simp; ring
  rw [e1, e2, e3]
  linarith

theorem klSched_k0_nonneg : 0 ≤ (klSched S h).k0 (schedParams S h) h := by
  unfold DirKLKLParams.k0
  have hmix : 0 ≤ (schedParams S h).κmix * (schedParams S h).ℓmix := by
    show 0 ≤ S.X.κmix * (1 / S.L2)
    have := S.X.κmix_pos; have := S.L2_pos; positivity
  have h1 : 0 ≤ (klSched S h).η := by show 0 ≤ dirKLRepConst / S.L2; have := dirKLRepConst_pos; have := S.L2_pos; positivity
  have h2 : 0 ≤ (klSched S h).δ := by show 0 ≤ (1 / S.L1) / S.L2; have := S.L1_pos; have := S.L2_pos; positivity
  have h3 : 0 ≤ Tests.klDyadicLower (klSched S h).κ (klSched S h).K0 (klSched S h).d1 h := by
    show 0 ≤ Tests.klDyadicLower (1/32) (16 * S.d1) (S.Ec h ^ 2) h
    unfold Tests.klDyadicLower
    have := klDyadicK_nonneg hlo hhi
    positivity
  linarith

end KL

section KLCal

variable {S : DirApproxSchedData} {h : ℝ} (G : DirKLSchedCal S) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include G hlo hhi

/-- The margin of the probability package at `c₀' = 0`: `Upper + δ + η ≤ κ_mix ℓ_mix` at `(κ, K₀, d₁') = (1/32, 16 d₁, E_c²)`; the term `2^{-J}`
is absorbed by `directResidual_startup_budgetExp` (`64 K_ϑ d₁ √d₁ / 2^J ≤ 1/(4 𝔏₂²)`). -/
theorem hmargin_sched :
    2 * (0:ℝ) + Tests.klDyadicUpper (klSched S h).κ (klSched S h).K0 (klSched S h).d1 h (schedParams S h).J + ((klSched S h).δ + (klSched S h).η) ≤ (schedParams S h).κmix * (schedParams S h).ℓmix := by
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
  show 2 * (0:ℝ) + Tests.klDyadicUpper (1 / 32) (16 * S.d1) (S.Ec h ^ 2) h S.J + ((1 / S.L1) / S.L2 + dirKLRepConst / S.L2) ≤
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
  have hk : 3 * (1 / (S.L1 * S.L2)) + dirKLRepConst / S.L2 ≤ S.X.κmix * (1 / S.L2) := by
    have h8 := G.κmix_lower
    have e : 3 * (1 / (S.L1 * S.L2)) + dirKLRepConst / S.L2 = (3 / S.L1 + dirKLRepConst) * (1 / S.L2) := by field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 3 / S.L1 ≤ 8 / S.L1 := div_le_div_of_nonneg_right (by norm_num) hL1p.le
    linarith
  linarith

end KLCal

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
