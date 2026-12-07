import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSmallWitnessNodes
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodExp
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLRetuneLoc

/-! # A consistency witness for `DirApproxV3KLAsmExpInputs` at the exponent `ϑ = 1/10400`

`docs/implementation/T5-v3-small-witness.md`.  The committed calibrated schedule `S = S2` (`cm = 1/32`, `Cm = 16`, `hF < hC`), the interval `h = hc0 = S.hC`, the Dirac
prior `P0` and the exact score `sc` (posterior mean `0`).  `inputsSmall s` inhabits `DirApproxV3KLAsmExpInputs S hc0 P0 (outputLaw P0 s) s sc NN (1/10400)` with

* the side family `kSm (1/10400) = {kS with cf := 1/10400}` (`c_s = 1/32`, `K_s = K_f = 16 d₁`) and the guards `momGuardsSm` at the exponent `1/10400`;
* the node/validation constants `knSm (1/936000)` (`c = ϑ/90`, `R² = 𝔡₂ + 8K/c`), `hKn, hKv, hεnB, hεv`, and the `lem:shift` scalars at `c_n = 1/936000`;
* the forward KL stage `klSm = schedKLParamsExp S hc0 (1/131) (1/𝔏₁) (1/32) (16 d₁) (E_c²)` with `schedKLGuardsExp` and `hk0` re-proved at `K₀ = 16 d₁`;
* the calibration `hcal` at `ϑ`: `sched_hcalExp` (no raised constants are needed: see `Parameters/DirApproxV3KLSmallWitnessCal`).

Instantiated: `dirKLAsm_certificates_sched_exp`, `dirKLAsm_residual_sched_exp`, `dirKLAsm_completeness_exp`, `dirKL_predictorCertificate_coarse_exp`, the chain route
`dirKLGoodIncl_of_expInputs_retune131` (`DirKLGoodNum` with `cf = 1/10400`) and `dirKL_probGood_compl_le_exp`.  The Dirac prior makes every flag set empty
(`RetAll = ∅`): this shows joint satisfiability of the hypotheses, not tightness of any bound. -/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.defProp false
namespace SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small
open SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.DirectApprox.CompExists SqrtDiffusion.Algorithm.DirectApprox.SchedExists SqrtDiffusion.Predictor SqrtDiffusion.Posterior

/-! ### The forward KL stage at `c₀ = 1/131` -/

/-- The retuned forward KL parameters of the witness (`c₀ = 1/131`, `κ = 1/32`, `K₀ = 16 d₁`, raw cache accuracy `E_c²`). -/
noncomputable def klSm : DirKLKLParams :=
  schedKLParamsExp S hc0 (1 / 131) (1 / S.L1) (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2)

lemma fmc32 : Posterior.forwardMomentsConst (1/32 : ℝ) = 385 := by
  unfold Posterior.forwardMomentsConst Posterior.forwardMomentsStartConst Posterior.forwardMomentsStartExp
  have hs : Real.sqrt 16384 = 128 := by
    rw [show (16384:ℝ) = 128 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have e1 : max 2 (4 / (1/32 : ℝ)) = 128 := by norm_num [max_def]
  have e2 : min ((1/32 : ℝ) / 4) 1 = 1 / 128 := by norm_num [min_def]
  rw [e1, e2]
  have e3 : (128 : ℝ) / (1 / 128) = 16384 := by norm_num
  rw [e3, hs]
  norm_num [max_def]

lemma fme32 : Posterior.forwardMomentsExp (1/32 : ℝ) = 1/1536 := by
  unfold Posterior.forwardMomentsExp Posterior.forwardMomentsStartExp
  norm_num [max_def, min_def]

lemma Ec_sq_le_d1 : S.Ec hc0 ^ 2 ≤ S.d1 := by
  have hd1 : (1 : ℝ) ≤ S.d1 := S.sched.common.one_lt_d1.le
  have h0 := S.Ec_nonneg hc0
  have h1 := S.Ec_le (le_refl S.hC)
  have htol := S.sched.retainedCal_tolerance_le_d2 hc0
  have hL2p := S.L2_pos
  have hL2 := S.L2_ge_big
  have h2 : S.tol hc0 / S.L2 ≤ S.d1 := by
    rw [div_le_iff₀ hL2p]
    have htol' : S.tol hc0 ≤ S.d2 := htol
    rw [S.d2_eq] at htol'
    linarith
  have h3 : S.Ec hc0 ^ 2 ≤ (Real.sqrt (S.tol hc0 / S.L2) / S.L2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h4 : (Real.sqrt (S.tol hc0 / S.L2) / S.L2) ^ 2 = S.tol hc0 / S.L2 / S.L2 ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by have := S.tol_pos hc0; positivity)]
  have h5 : S.tol hc0 / S.L2 / S.L2 ^ 2 ≤ S.tol hc0 / S.L2 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have : 1 ≤ S.L2 ^ 2 := by nlinarith
    have h6 : 0 ≤ S.tol hc0 / S.L2 := by have := S.tol_pos hc0; positivity
    nlinarith [mul_le_mul_of_nonneg_left this h6, div_mul_cancel₀ (S.tol hc0) hL2p.ne']
  linarith

/-- The quadrature error `K_H` of the dyadic certificate at `(κ, K₀, d₁') = (1/32, 16 d₁, E_c²)` is at most `(385·17·1536 + 1) d₁`. -/
lemma klDyadicK_le : Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2) ≤ (385 * 17 * 1536 + 1) * S.d1 := by
  unfold Tests.klDyadicK
  rw [fmc32, fme32]
  have hE := Ec_sq_le_d1
  have : 385 * (16 * S.d1 + S.Ec hc0 ^ 2) / (1 / 1536) = 385 * 1536 * (16 * S.d1 + S.Ec hc0 ^ 2) := by field_simp
  rw [this]; nlinarith

lemma klDyadicK_nonneg : 0 ≤ Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2) := by
  unfold Tests.klDyadicK
  rw [fmc32, fme32]
  have := S.d1_pos
  positivity

theorem hk0_sm : klSm.k0 Pc hc0 ≤ S.j0 hc0 := by
  unfold DirKLKLParams.k0 DirApproxSchedData.j0
  have hL1 := S.L1_ge
  have hL2 := S.L2_pos
  have hL2b := S.L2_ge_big
  have hh : 0 < hc0 := S.sched.hC_pos
  have hd1 : (1 : ℝ) ≤ S.d1 := S.sched.common.one_lt_d1.le
  have hB : 0 ≤ Real.exp 1 * Tests.mixedTimeSourceBudget hc0 S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol hc0) := by
    have h2 := S.L1_pos
    have h5 : 0 < S.tol hc0 := S.sched.tolerance_pos hc0
    have h6 := S.d2_pos
    unfold Tests.mixedTimeSourceBudget
    positivity
  have e1 : Pc.κmix * Pc.ℓmix = S.X.κmix * (1 / S.L2) := rfl
  have hlow : Tests.klDyadicLower klSm.κ klSm.K0 klSm.d1 hc0 ≤ 1 / (8 * S.L2) := by
    show Tests.klDyadicLower (1/32) (16 * S.d1) (S.Ec hc0 ^ 2) hc0 ≤ 1 / (8 * S.L2)
    unfold Tests.klDyadicLower
    have hK := klDyadicK_le
    have hh2 : hc0 ^ 2 * S.d1 ≤ 1 / S.L2 ^ 7 := by
      have h2 := S.sched.retainedCal_h_sq_mul_d2_le hh.le (le_refl S.hC)
      have hd12 : S.d1 ≤ S.d2 := by rw [S.d2_eq]; nlinarith
      have : hc0 ^ 2 * S.d1 ≤ hc0 ^ 2 * S.d2 := mul_le_mul_of_nonneg_left hd12 (by positivity)
      refine (this.trans h2).trans ?_
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc 18 * hc0 ^ 2 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2)
        ≤ 18 * hc0 ^ 2 * ((385 * 17 * 1536 + 1) * S.d1) := by gcongr
      _ = 18 * (385 * 17 * 1536 + 1) * (hc0 ^ 2 * S.d1) := by ring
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
  have e2 : klSm.η = (1 / S.L1) / S.L2 := rfl
  have e3 : klSm.δ = (1 / S.L1) / S.L2 := rfl
  have hhh : (1 / S.L1) / S.L2 + (1 / S.L1) / S.L2 ≤ 1 / (8 * S.L2) := by
    rw [← add_div, div_le_div_iff₀ hL2 (by positivity)]
    have : 1 / S.L1 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  have e4 : 1 / (8 * S.L2) + 1 / (8 * S.L2) = 1 / (4 * S.L2) := by field_simp; ring
  rw [e1, e2, e3]
  linarith

/-- The margin of the probability package at `c₀' = 0`: `Upper + δ + η ≤ κ_mix ℓ_mix` at `(κ, K₀, d₁') = (1/32, 16 d₁, E_c²)`; the term `2^{-J}`
is absorbed by `directResidual_startup_budgetExp` (`64 K_ϑ d₁ √d₁ / 2^J ≤ 1/(4 𝔏₂²)`). -/
theorem hmargin_sm :
    2 * (0:ℝ) + Tests.klDyadicUpper klSm.κ klSm.K0 klSm.d1 hc0 Pc.J + (klSm.δ + klSm.η) ≤ Pc.κmix * Pc.ℓmix := by
  have hL1 := S.L1_ge
  have hL2 := S.L2_pos
  have hL2h := L2_huge
  have hd1 : (1 : ℝ) ≤ S.d1 := S.sched.common.one_lt_d1.le
  have hh : 0 < hc0 := S.sched.hC_pos
  have hh1 : hc0 ≤ 1 := S.hC_le_one
  have hmix : (1:ℝ) ≤ S.X.κmix := le_rfl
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
  show 2 * (0:ℝ) + Tests.klDyadicUpper (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2) hc0 S.J + ((1 / S.L1) / S.L2 + (1 / S.L1) / S.L2) ≤
    S.X.κmix * (1 / S.L2)
  have hK := klDyadicK_le
  have hK0 := klDyadicK_nonneg
  have hE := Ec_sq_le_d1
  have hEc0 : 0 ≤ S.Ec hc0 ^ 2 := by positivity
  unfold Tests.klDyadicUpper
  have hh2 : hc0 ^ 2 * S.d1 ≤ 1 / S.L2 ^ 7 := by
    have h2 := S.sched.retainedCal_h_sq_mul_d2_le hh.le (le_refl S.hC)
    have hd12 : S.d1 ≤ S.d2 := by rw [S.d2_eq]; nlinarith
    have : hc0 ^ 2 * S.d1 ≤ hc0 ^ 2 * S.d2 := mul_le_mul_of_nonneg_left hd12 (by positivity)
    refine (this.trans h2).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hL7 : S.L2 ^ 2 ≤ S.L2 ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- first term
  have t1 : 54 * hc0 ^ 2 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2) ≤ 54 * (385 * 17 * 1536 + 1) * (1 / S.L2 ^ 7) := by
    calc 54 * hc0 ^ 2 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2)
        ≤ 54 * hc0 ^ 2 * ((385 * 17 * 1536 + 1) * S.d1) := by gcongr
      _ = 54 * (385 * 17 * 1536 + 1) * (hc0 ^ 2 * S.d1) := by ring
      _ ≤ _ := by gcongr
  -- second term
  have hhalf : ((1 : ℝ) / 2) ^ S.J = 1 / 2 ^ S.J := by rw [one_div_pow]
  have t2 : ((1 : ℝ) / 2) ^ S.J * hc0 * (6 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2) +
      9 * (2 * (16 * S.d1) / (1 / 32) + 2 * S.Ec hc0 ^ 2)) ≤ 1e8 / (256 * S.L2 ^ 2) := by
    have hin : 6 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2) + 9 * (2 * (16 * S.d1) / (1 / 32) + 2 * S.Ec hc0 ^ 2) ≤ 1e8 * S.d1 := by
      have e : 2 * (16 * S.d1) / (1 / 32) = 1024 * S.d1 := by ring
      rw [e]
      nlinarith
    have hin0 : 0 ≤ 6 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2) + 9 * (2 * (16 * S.d1) / (1 / 32) + 2 * S.Ec hc0 ^ 2) := by
      have := S.d1_pos; positivity
    rw [hhalf]
    have hp : 0 ≤ 1 / (2 : ℝ) ^ S.J := by positivity
    calc 1 / (2 : ℝ) ^ S.J * hc0 * (6 * Tests.klDyadicK (1 / 32) (16 * S.d1) (S.Ec hc0 ^ 2) +
          9 * (2 * (16 * S.d1) / (1 / 32) + 2 * S.Ec hc0 ^ 2))
        ≤ 1 / (2 : ℝ) ^ S.J * 1 * (1e8 * S.d1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hh1 hp) hin hin0 (by positivity)
      _ = 1e8 * (S.d1 / 2 ^ S.J) := by ring
      _ ≤ 1e8 * (1 / (256 * S.L2 ^ 2)) := by gcongr
      _ = 1e8 / (256 * S.L2 ^ 2) := by ring
  have hA : 54 * (385 * 17 * 1536 + 1) * (1 / S.L2 ^ 7) ≤ 1 / (4 * S.L2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : (1e100 : ℝ) ^ 1 ≤ S.L2 := by simpa using hL2h.trans' (by norm_num)
    have : (S.L2) ^ 7 = S.L2 * S.L2 ^ 6 := by ring
    have h66 : (10 : ℝ) ^ 100 ≤ S.L2 ^ 6 := by
      have : (10 : ℝ) ^ 100 ≤ S.L2 := hL2h
      calc (10 : ℝ) ^ 100 ≤ S.L2 := this
        _ = S.L2 ^ 1 := (pow_one _).symm
        _ ≤ S.L2 ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hB' : 1e8 / (256 * S.L2 ^ 2) ≤ 1 / (4 * S.L2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hC' : (1 / S.L1) / S.L2 + (1 / S.L1) / S.L2 ≤ 1 / (4 * S.L2) := by
    rw [← add_div, div_le_div_iff₀ hL2 (by positivity)]
    have : 1 / S.L1 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  have hD' : 1 / (4 * S.L2) + 1 / (4 * S.L2) + 1 / (4 * S.L2) ≤ 1 / S.L2 := by
    have : 3 / (4 * S.L2) ≤ 1 / S.L2 := by
      rw [div_le_div_iff₀ (by positivity) hL2]; nlinarith
    linarith [show 1 / (4 * S.L2) + 1 / (4 * S.L2) + 1 / (4 * S.L2) = 3 / (4 * S.L2) by ring]
  have : 1 / S.L2 ≤ S.X.κmix * (1 / S.L2) := by nlinarith [one_div_pos.2 hL2]
  linarith

/-! ### The side family, the node constants and the inputs (any exponent `ϑ ∈ [10⁻⁶, 1/32]`) -/

lemma cn_ge {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) : 1 / 10 ^ 9 ≤ ϑ / 90 := by
  have : (1 : ℝ) / 10 ^ 9 ≤ (1 / 10 ^ 6) / 90 := by norm_num
  have h : (1 / 10 ^ 6 : ℝ) / 90 ≤ ϑ / 90 := div_le_div_of_nonneg_right h0 (by norm_num)
  linarith

lemma cn_le {ϑ : ℝ} (h1 : ϑ ≤ 1 / 32) : ϑ / 90 ≤ 1 / 2880 := by
  have h : ϑ / 90 ≤ (1 / 32) / 90 := div_le_div_of_nonneg_right h1 (by norm_num)
  have : (1 / 32 : ℝ) / 90 = 1 / 2880 := by norm_num
  linarith

lemma cn_pos {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) : (0 : ℝ) < ϑ / 90 :=
  lt_of_lt_of_le (by norm_num) (cn_ge h0)

lemma hκL32 : 12 ≤ (1 / 32 : ℝ) * S.L2 := by have := S.L2_ge_big; linarith

theorem klSm_guards : DirKLKLGuards S hc0 klSm :=
  schedKLGuardsExp S S2_hF_le_hC le_rfl (by norm_num) (by norm_num) hFr0 (by norm_num)
    (by have := S.d1_pos; positivity) hκL32

lemma klSm_k0_nonneg : 0 ≤ klSm.k0 Pc hc0 := by
  unfold DirKLKLParams.k0
  have hmix := hκk0
  have h1 : 0 ≤ klSm.η := by show 0 ≤ (1 / S.L1) / S.L2; have := S.L1_pos; have := S.L2_pos; positivity
  have h2 : 0 ≤ klSm.δ := by show 0 ≤ (1 / S.L1) / S.L2; have := S.L1_pos; have := S.L2_pos; positivity
  have h3 : 0 ≤ Tests.klDyadicLower klSm.κ klSm.K0 klSm.d1 hc0 := by
    show 0 ≤ Tests.klDyadicLower (1/32) (16 * S.d1) (S.Ec hc0 ^ 2) hc0
    unfold Tests.klDyadicLower
    have := klDyadicK_nonneg
    positivity
  linarith

/-- **The witness structure at every exponent `ϑ ∈ [10⁻⁶, 1/32]`**: side family `kSm ϑ` (`c_f = ϑ`), node constants `knSm (ϑ/90)`. -/
noncomputable def inputsSmallθ (ϑ : ℝ) (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32) (s : ℝ) :
    DirApproxV3KLAsmExpInputs S hc0 P0 (Channel.outputLaw P0 s) s sc NN ϑ where
  hϑlo := (by unfold SqrtDiffusion.RhoJ.ExpG.thetaLo; norm_num : SqrtDiffusion.RhoJ.ExpG.thetaLo ≤ 1 / 10 ^ 6).trans h0
  hϑhi := h1
  hNJ := hNJ'
  hscore := sc_meas
  hmu := le_rfl
  hcρJ := hcρJ0
  k := kSm ϑ
  hGs := kSm_guards_start _
  hGf := momGuardsSm h0 h1
  hkc := rfl
  hstart_exp := ⟨h1, le_rfl⟩
  hexp_chain := ⟨le_rfl, le_rfl⟩
  kn := knSm (ϑ / 90)
  kv := knSm (ϑ / 90)
  hGn := gn_guards_sm (cn_ge h0) (cn_le h1)
  hGv := gn_guards_sm (cn_ge h0) (cn_le h1)
  hknc := rfl
  hkvc := rfl
  hκn := by have := S.X.κp_gt; show 0 ≤ S.X.κp; linarith
  hcn0 := cn_pos h0
  hcn := le_rfl
  hκv := by have := S.X.κp_gt; show 0 ≤ S.X.κp; linarith
  hcv0 := cn_pos h0
  hcv := le_rfl
  hKn := hKn_sm (by linarith [show (0:ℝ) ≤ 1 / 10 ^ 6 by norm_num]) h1
  hKv := hKn_sm (by linarith [show (0:ℝ) ≤ 1 / 10 ^ 6 by norm_num]) h1
  hεnB := hεnB_sm _ rfl rfl rfl rfl (cn_ge h0) (cn_le h1)
  hεv := hεnB_sm _ rfl rfl rfl rfl (cn_ge h0) (cn_le h1)
  hEcK := hEcK0
  Rs := RsSm (ϑ / 90)
  hK1 := Knode_ge_one
  hRs := Real.sqrt_nonneg _
  hKR := hKR_sm (cn_ge h0) (cn_le h1)
  hradius := hrad_sm (cn_ge h0) (cn_le h1)
  hD := hD_sm (cn_ge h0) (cn_le h1)
  hDq := hDq_sm (cn_ge h0)
  hκL := hκL0
  hh2 := hh2_0
  kl := klSm
  hkl := klSm_guards
  hk0 := hk0_sm
  hcal := sched_hcalExp S h0 h1
  hJc := S.sched.common.J_pos
  fail := fail0 (knSm (ϑ / 90)) (knSm (ϑ / 90)) (kSm ϑ) klSm s rfl

/-- **The witness at `ϑ = 1/10400`** (the exponent that the forward moments supply at every `d₁ ≥ 1`). -/
noncomputable def inputsSmall (s : ℝ) :
    DirApproxV3KLAsmExpInputs S hc0 P0 (Channel.outputLaw P0 s) s sc NN (1 / 10400) :=
  inputsSmallθ (1 / 10400) (by norm_num) (by norm_num) s

/-! ### Instantiation of the per-history theorems (any `ϑ`) -/

lemma hprecSm : ∀ j : Fin (Pc.J + 2), Tests.approxKLPrecision (Real.exp (3 * hc0)) Pc.a Pc.J j * 2 ^ 2 * klSm.D ≤
      Posterior.conditioningPrecisionThreshold (klSm.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (klSm.c0 / 2) (klSm.C0 + klSm.c0) klSm.rate) :=
  fun j => S.klPrecisionExp_ok (c := 1 / 131) (by norm_num) (by norm_num) S2_hF_le_hC le_rfl j

theorem good_univ_sm {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    q ∈ dirKLAsmGood P0 Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 sc (kSm ϑ) (knSm (ϑ / 90))
      (knSm (ϑ / 90)) (S.Ec hc0) klSm := by
  have hd1 := S.d1_pos
  have hd2 := S.d2_pos
  have ht := S.tol_pos hc0
  have hL1 := S.L1_pos
  have hL2 := S.L2_pos
  have hκp : 0 ≤ S.X.κp := by have := S.X.κp_gt; linarith
  have hcnpos : (0:ℝ) ≤ ϑ / 90 := (cn_pos h0).le
  intro σ _
  refine ⟨side0 _ _ s hc0 (kSm ϑ) (knSm (ϑ / 90)) (knSm (ϑ / 90)) (S.Ec hc0) klSm hh0 (S.Ec_nonneg hc0) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by show 0 ≤ 16 * S.d1; positivity) (by show 0 ≤ 16 * S.d1; positivity) hcC hcC hcC hL0
    (by show 0 ≤ (1 / S.L1) / S.L2; positivity) (by show 0 ≤ 12 * S.tol hc0; positivity)
    (by show 0 ≤ 1 * (12 * S.d2); positivity) (by show 0 ≤ 16 * S.d1; positivity) (by show 0 ≤ S.Ec hc0 ^ 2; positivity)
    hprecSm σ q,
    notBad0 _ _ s hc0 (knSm (ϑ / 90)) (knSm (ϑ / 90)) (S.Ec hc0) klSm hκm0 hL0 (S.Ec_nonneg hc0) hcnpos hκp hcC hcnpos hκp hcC
      klSm_k0_nonneg σ q⟩

theorem rej0_sm (ϑ : ℝ) (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    q ∉ ⋃ σ, dirApproxV3KLReach Pc (schedParams_two_le_J S hc0) s hc0 sc σ ∩
      dirKLAsmRejFlag P0 Pc (schedParams_two_le_J S hc0) s hc0 sc (kSm ϑ) (S.Ec hc0) σ := by
  intro hq
  obtain ⟨σ, hσ⟩ := mem_iUnion.1 hq
  exact hσ.2.1.2 (dirKLMomDecision_of_decision σ (decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q σ))

theorem rejKL0_sm (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    q ∉ dirKLKLRejFlag P0 Pc s hc0 sc klSm 0 := by
  intro hq
  have hdec := decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q (.eulerCov (Fin.last Pc.J))
  have hdec' : dirApproxV3KLDecision Pc (schedParams_two_le_J S hc0) s hc0 sc q.1 (dirApproxV3KLToSeeds q.2)
      (.eulerCov (Fin.last Pc.J)) = true := hdec
  simp only [dirApproxV3KLDecision, Bool.and_eq_true] at hdec'
  have : dirApproxV3KLVKLDecision Pc s hc0 sc q.1 (dirApproxV3KLToSeeds q.2) = true := by simpa using hdec'.2
  have h2 := hq.1.1
  simp only [Set.mem_ofPred_eq] at h2
  rw [this] at h2
  exact Bool.noConfusion h2

/-- Item (i) (certificates) at the witness. -/
noncomputable def wit_certificates_small (ϑ : ℝ) (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32) (s : ℝ)
    (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :=
  dirKLAsm_certificates_sched_exp S P0 (Channel.outputLaw P0 s) s sc compBoundsX (inputsSmallθ ϑ h0 h1 s) S2_hF_le_hC le_rfl q
    (good_univ_sm h0 s q) (decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q)

/-- Item (i) (residual) at the witness. -/
noncomputable def wit_residual_small (ϑ : ℝ) (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32) (s : ℝ)
    (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :=
  dirKLAsm_residual_sched_exp S P0 (Channel.outputLaw P0 s) s sc (inputsSmallθ ϑ h0 h1 s) S2_hF_lt_hC le_rfl compBoundsX compExtraX q
    (good_univ_sm h0 s q) (decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q)
    (wit_resid Pc hκr0 s hc0 q.1 (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) (dirApproxV3KLToSeeds q.2))

/-- Item (iii) (completeness) at the witness. -/
theorem wit_completeness_small (ϑ : ℝ) (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32) (s : ℝ)
    (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    (dirApproxV3KLCoarsePotential Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 q.1
      (dirApproxV3KLToSeeds q.2) sc).accepted = true :=
  dirKLAsm_completeness_exp S P0 (Channel.outputLaw P0 s) s sc compBoundsX (inputsSmallθ ϑ h0 h1 s) S2_hF_le_hC le_rfl q
    (good_univ_sm h0 s q) (rej0_sm ϑ s q) (rejKL0_sm s q)
    (by rw [cov0, frob0, Real.sqrt_zero]; have := hκm0; show 0 ≤ Pc.κmom * Pc.L / 4; positivity)
    (fun l => by rw [cache0, target0]; have := hκm0; show 0 ≤ Pc.κmom * Pc.L / 20; positivity)
    (fun kk pp => by rw [cache0, target0]; have := hκm0; show 0 ≤ Pc.κmom * Pc.L / 20; positivity)
    (by rw [klForward0]) le_rfl
    (schedComp_hexact_wide S P0 s hc0 q.1 S2_hF_le_hC le_rfl (wit_wide s hc0 q.1))

/-- The probability package at the witness (`c₀' = 0`). -/
noncomputable def wit_package_small (ϑ : ℝ) (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32) (s : ℝ) :=
  dirKL_predictorCertificate_coarse_exp S P0 (Channel.outputLaw P0 s) s sc (inputsSmallθ ϑ h0 h1 s) S2_hF_lt_hC le_rfl (c0' := 0)
    hmargin_sm

/-! ### The chain route and the probability of `Goodᶜ ∩ Acc` -/

lemma half_sqrt_d2' : Real.sqrt S.d2 / 2 ≤ Real.sqrt S.d2 := half_le_self (Real.sqrt_nonneg _)

/-- `DirKLGoodNum` at the witness (side family `cf = ϑ ≤ θ_*(d₁)`, node radius `R_n ≥ √𝔡₂`). -/
theorem numSmall (ϑ : ℝ) (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32)
    (hcf : ϑ ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1)) (s : ℝ) :
    DirKLGoodNum hc0 S.d1 (S.Ec hc0) (kSm ϑ) (knSm (ϑ / 90)) (knSm (ϑ / 90)) where
  hd1 := S.sched.common.one_lt_d1.le
  hh := hh0
  h3 := (dirKLGood_small_step S S2_hF_le_hC le_rfl).1
  h3e := (dirKLGood_small_step S S2_hF_le_hC le_rfl).2
  hsmall := dirKLGood_small_cache S P0 (Channel.outputLaw P0 s) s sc (inputsSmallθ ϑ h0 h1 s) S2_hF_le_hC le_rfl
  hstart32 := ⟨le_rfl, le_rfl⟩
  hcf := hcf
  hKf := le_rfl
  hRs := dirKLGood_anchor_radius S le_rfl half_sqrt_d2'
  hRn := dirKLGood_anchor_radius S le_rfl ((half_sqrt_d2').trans (RnSm_ge_sqrt_d2 (cn_pos h0)))
  hRv := dirKLGood_anchor_radius S le_rfl ((half_sqrt_d2').trans (RnSm_ge_sqrt_d2 (cn_pos h0)))

/-- **The deterministic inclusions `DirKLGoodIncl` through the chain route at the witness** (`dirKLGoodIncl_of_expInputs_retune131`), with every scalar
hypothesis discharged. -/
theorem wit_incl_small (ϑ : ℝ) (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32)
    (hcf : ϑ ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1)) (s : ℝ) :
    DirKLGoodIncl P0 Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 sc (kSm ϑ) (knSm (ϑ / 90)) (knSm (ϑ / 90))
      (S.Ec hc0) klSm :=
  dirKLGoodIncl_of_expInputs_retune131 S P0 (Channel.outputLaw P0 s) s sc (inputsSmallθ ϑ h0 h1 s) S2_hF_le_hC le_rfl
    (numSmall ϑ h0 h1 hcf s)
    (c := 1 / 131) (ϑk := 1 / S.L1) (κ := 1 / 32) (K0 := 16 * S.d1) rfl (by norm_num) le_rfl le_rfl le_rfl

lemma intdim_le_card' {d : ℕ} (hd : 1 ≤ d) (t : ℝ) (A : Set E) :
    Channel.intrinsicDimension d t A ≤ d := by
  unfold Channel.intrinsicDimension Channel.intrinsicDimensionENN
  have h1 : max 1 (min (d : ℝ≥0∞) (⨅ r : {r : NNReal // 0 < r}, Channel.coveringDimensionCost t r.1 A)) ≤ (d : ℝ≥0∞) :=
    max_le (by exact_mod_cast hd) (min_le_left _ _)
  have := ENNReal.toReal_mono (by simp) h1
  simpa using this

/-- **`dirKL_probGood_compl_le_exp` at the witness**: the bound on `(μ ⊗ ν)(Goodᶜ ∩ Acc)` through the chain route. -/
theorem wit_final_small (ϑ : ℝ) (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32)
    (hcf : ϑ ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1)) (s : ℝ) :
    ∃ B : ℝ≥0∞, (Channel.outputLaw P0 s).prod (dirApproxV3KLSeedLaw Pc (Fin S.data.d))
        ((dirKLAsmGood P0 Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 sc (kSm ϑ) (knSm (ϑ / 90))
          (knSm (ϑ / 90)) (S.Ec hc0) klSm)ᶜ ∩ dirKLAcc Pc (schedParams_two_le_J S hc0) s hc0 sc) ≤ B := by
  have hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) (Real.exp (-2 * s)) (P0.support) ≤ S.data.dstar := by
    have h1 := intdim_le_card' (d := Fintype.card (Fin S.data.d)) (by simpa using S.data.two_le_d.trans' (by norm_num))
      (Real.exp (-2 * s)) P0.support
    refine h1.trans (le_of_eq ?_)
    simp [S, S2, dataB]
  exact ⟨_, dirKL_probGood_compl_le_exp S P0 (Channel.outputLaw P0 s) s sc (inputsSmallθ ϑ h0 h1 s) S2_hF_le_hC le_rfl
    (wit_incl_small ϑ h0 h1 hcf s)
    (δ := Real.exp (-2 * s)) (dstar := S.data.dstar) (p := S.L1) (Real.exp_pos _) (by simp)
    hd (by have := S.L1_pos; positivity) rfl rfl
    (fun e => by simp [Oracle.restrictedQueryLaw, dirKLGoodRetE, inputsSmallθ, fail0]; exact Measure.zero_le _)⟩

/-! ### The instances `ϑ = 1/10400` (supplied by the forward moments at every `d₁ ≥ 1`) and `ϑ = 1/330` (admissible at this schedule's `d₁ ≥ 10⁵⁴`) -/

lemma d1_huge : (10 : ℝ) ^ 54 ≤ S.d1 := by
  have h := S.sched.retainedCal_n0_add_L1_le_d1
  have hn := S.sched.n0_pos
  have := S.ten_pow_54_le_L1
  linarith

/-- `ϑ = 1/10400`: the `d₁`-free exponent condition (`schedKLExp_c0_admissible_free`). -/
theorem hcf_10400 : (1 / 10400 : ℝ) ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1) :=
  schedKLExp_c0_admissible_free S.sched.common.one_lt_d1.le

/-- `ϑ = 1/330`: admissible at this schedule, `d₁ ≥ 10⁵⁴`, since `(1/131)·16 d₁/(40 d₁ + 1218) → 2/655 > 1/330`. -/
theorem hcf_330 : (1 / 330 : ℝ) ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1) := by
  have h := d1_huge
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness.Small
