import SqrtDiffusion.Algorithm.V3ClaimAWireParams
import SqrtDiffusion.Parameters.DirApproxCompMargins

/-!
# The coarse lag margin `eq:coarse-lag-margin`

The unlagged guiding trajectory of `eq:guiding-trajectory` evaluates the candidate at the current
time, so `prop:remaining-drift` carries the extra term `η J² Ω` with `Ω ≲ √K₀ + ε_h`
(`remainingDrift_lp_bound_doc`).  On a coarse interval the corrector uses `K₀ = 16 𝔡₁`, so
`√K₀ + ε_h = 4√𝔡₁ + ε_h`, and this term has to fit inside the clipping radius
`R_h = C_clip[ε_h + √(η h 𝔏₁) L_h]`.

`eq:coarse-lag-margin` of `app:parameters` reads
`η J² Ω/ε_h ≲_log √(η 𝔡₁/L_h) + η = 𝔏₂²√(η h 𝔡₂/𝔏₂) + η ≤ 𝔏₂⁻² + 𝔏₂⁻¹ ≪_log 1`.
The two halves are proved here separately:

* `eta_sqrt_d1_le`: `η√𝔡₁ ≤ ε_h/𝔏₂`, by squaring and `η h̄ 𝔡₂ ≤ 𝔏₂⁻⁵`
  (`retainedCal_eta_mul_barH_mul_d2_le`) together with `ε_h² = η L_h` and
  `h̄ L_h = 𝔏₂⁻⁴`.  This is the `√(η𝔡₁/L_h)` term, with `h̄ = max{h,h_f}` in place of `h`
  (so `𝔏₂⁻¹` rather than the manuscript's `𝔏₂⁻²`; both are `≪_log 1`).
* `eta_le_inv_L2` (already available): `η ≤ 𝔏₂⁻¹`.

The polynomial loss `J² ≤ 𝔏₁⁴` and the absolute constant `remainingDriftConst (1/32)` are absorbed
by `𝔏₂ ≥ 𝔏₁^{32}` (`CL2_ge_thirtyTwo`, a *consequence* of `RetainedCalibration`, not an added
hypothesis) and `𝔏₁ ≥ 2 C_clip ≥ 2 clipMin ≥ 10¹²` (`ClipHyp`).  This matches the order of choice of
`app:parameters`, where `C_{𝔏₂}` is fixed before `C_clip` and `C_{𝔏₁}` last.

`coarse_hclip_guiding` is the combined premise for the retargeted (unlagged) corrector: the
`coarse_hclip` terms at `R_h/8` plus the lag term at `R_h/8`.
-/

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1000

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.CorrectorV3

/-! ### The absolute constant of `eq:remaining-drift` at `κ = 1/32` -/

theorem forwardMomentsStartConst_32 : Posterior.forwardMomentsStartConst (1 / 32) = 128 := by
  unfold Posterior.forwardMomentsStartConst
  norm_num

theorem forwardMomentsConst_32 : Posterior.forwardMomentsConst (1 / 32) = 385 := by
  unfold Posterior.forwardMomentsConst
  rw [forwardMomentsStartConst_32]
  have hs : Posterior.forwardMomentsStartExp (1 / 32 : ℝ) = 1 / 128 := by
    unfold Posterior.forwardMomentsStartExp; norm_num
  rw [hs]
  have h1 : (128 : ℝ) / (1 / 128) = 128 ^ 2 := by norm_num
  rw [h1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 128)]
  norm_num

theorem remainingDriftOmegaConst_32 :
    remainingDriftOmegaConst (1 / 32) = 388 * Real.exp 385 := by
  unfold remainingDriftOmegaConst
  rw [forwardMomentsConst_32]
  norm_num

/-- `exp 385 ≤ 3^385`. -/
theorem exp_385_le : Real.exp 385 ≤ 3 ^ 385 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hp : Real.exp 1 ^ (385 : ℕ) ≤ 3 ^ (385 : ℕ) := pow_le_pow_left₀ h0 he 385
  have he2 : Real.exp 1 ^ (385 : ℕ) = Real.exp 385 := by
    rw [← Real.exp_nat_mul]; norm_num
  rwa [he2] at hp

/-- The value of `remainingDriftConst` at `κ = 1/32`. -/
theorem remainingDriftConst_32_eq : remainingDriftConst (1 / 32) =
    192 * (1 + 1536) + 5 + 66 * Real.exp 1 * (388 * Real.exp 385) := by
  unfold remainingDriftConst
  rw [remainingDriftOmegaConst_32, forwardMomentsExp_32]
  norm_num

theorem remainingDriftConst_32_nonneg : 0 ≤ remainingDriftConst (1 / 32) := by
  rw [remainingDriftConst_32_eq]
  have h1 := (Real.exp_pos (1 : ℝ)).le
  have h2 := (Real.exp_pos (385 : ℝ)).le
  positivity

/-- The absolute constant of `eq:remaining-drift` at `κ = 1/32` is at most `3^400`. -/
theorem remainingDriftConst_32_le : remainingDriftConst (1 / 32) ≤ 3 ^ 400 := by
  have hE : (1 : ℝ) ≤ 3 ^ (385 : ℕ) := one_le_pow₀ (by norm_num)
  have h385 := exp_385_le
  have he1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have he0 : (0 : ℝ) < Real.exp 385 := Real.exp_pos _
  have hval := remainingDriftConst_32_eq
  rw [hval]
  have hmul : 66 * Real.exp 1 * (388 * Real.exp 385) ≤ 66 * 3 * (388 * 3 ^ (385 : ℕ)) := by
    have h1 : 66 * Real.exp 1 ≤ 66 * 3 := by linarith
    have h2 : (388 : ℝ) * Real.exp 385 ≤ 388 * 3 ^ (385 : ℕ) := by linarith
    have h3 : (0 : ℝ) ≤ 388 * Real.exp 385 := by positivity
    have h4 : (0 : ℝ) ≤ 66 * 3 := by norm_num
    calc 66 * Real.exp 1 * (388 * Real.exp 385) ≤ 66 * 3 * (388 * Real.exp 385) :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ 66 * 3 * (388 * 3 ^ (385 : ℕ)) := mul_le_mul_of_nonneg_left h2 h4
  have hpow : (3 : ℝ) ^ (400 : ℕ) = 3 ^ (15 : ℕ) * 3 ^ (385 : ℕ) := by
    rw [← pow_add]
  rw [hpow]
  have h15 : (3 : ℝ) ^ (15 : ℕ) = 14348907 := by norm_num
  rw [h15]
  have h76 : (66 : ℝ) * 3 * (388 * 3 ^ (385 : ℕ)) = 76824 * 3 ^ (385 : ℕ) := by ring
  rw [h76] at hmul
  have hgen : ∀ Y : ℝ, 1 ≤ Y → 66 * Real.exp 1 * (388 * Real.exp 385) ≤ 76824 * Y →
      192 * (1 + 1536) + 5 + 66 * Real.exp 1 * (388 * Real.exp 385) ≤ 14348907 * Y := by
    intro Y h1 h2; linarith
  exact hgen _ hE hmul

/-! ### `C_{𝔏₂} ≥ 32` -/

/-- `C_{𝔏₂} ≥ 32`, from `C_{𝔏₂} ≥ 2(m_l + C_Ω + 4)` (`RetainedCalibration`), `m_l ≥ 4` and
`C_Ω ≥ m_l + 4` (`DirApproxAnalysisBounds`).  This is a consequence of the bundled calibration,
not an extra hypothesis. -/
theorem CL2_ge_thirtyTwo (S : DirApproxSchedData) : 32 ≤ S.c.CL2 := by
  have h1 := S.CL2_ge
  have h2 := S.bounds.ml_ge
  have h3 := S.bounds.COmega_ge
  omega

/-- `𝔏₁^{32} ≤ 𝔏₂`. -/
theorem L1_pow_thirtyTwo_le_L2 (S : DirApproxSchedData) : S.L1 ^ 32 ≤ S.L2 :=
  S.L1_pow_le_L2 (CL2_ge_thirtyTwo S)

/-! ### The two halves of `eq:coarse-lag-margin` -/

section Coarse
variable {S : DirApproxSchedData}

/-- `η√𝔡₁ ≤ ε_h/𝔏₂`, the term `√(η𝔡₁/L_h)` of `eq:coarse-lag-margin`. -/
theorem eta_sqrt_d1_le {h : ℝ} (hhi : h ≤ S.hC) :
    S.eta * Real.sqrt S.d1 ≤ S.eps h / S.L2 := by
  have hL := S.L2_pos
  have hd1 := S.d1_pos
  have hη := S.sched.eta_pos
  have hb := S.sched.barH_pos h
  have hrhs : 0 ≤ S.eps h / S.L2 := by
    have := (S.sched.epsilon_pos h).le; positivity
  -- `η h̄ 𝔡₁ 𝔏₂⁶ ≤ 1`, from `η h̄ 𝔡₂ ≤ 𝔏₂⁻⁵` and `𝔡₂ = 𝔏₂𝔡₁`.
  have h5 : (0 : ℝ) < S.L2 ^ 5 := by positivity
  have key : S.eta * S.sched.barH h * S.d1 * S.L2 ^ 6 ≤ 1 := by
    have hbd : S.eta * S.sched.barH h * (S.L2 * S.d1) ≤ 1 / S.L2 ^ 5 :=
      S.sched.retainedCal_eta_mul_barH_mul_d2_le hhi
    have hm := mul_le_mul_of_nonneg_right hbd h5.le
    have he : (1 / S.L2 ^ 5) * S.L2 ^ 5 = 1 := by field_simp
    rw [he] at hm
    nlinarith [hm]
  -- `h̄ L_h = 𝔏₂⁻⁴`
  have hbt : S.sched.barH h * S.tol h = 1 / S.L2 ^ 4 := S.sched.retainedCal_barH_mul_tolerance h
  -- `η 𝔡₁ 𝔏₂² ≤ L_h`
  have hmain : S.eta * S.d1 * S.L2 ^ 2 ≤ S.tol h := by
    have h4 : (0 : ℝ) < S.L2 ^ 4 := by positivity
    have hlt : (S.eta * S.d1 * S.L2 ^ 2) * S.sched.barH h ≤ S.tol h * S.sched.barH h := by
      have e1 : (S.eta * S.d1 * S.L2 ^ 2) * S.sched.barH h * S.L2 ^ 4 =
          S.eta * S.sched.barH h * S.d1 * S.L2 ^ 6 := by ring
      have e2 : S.tol h * S.sched.barH h * S.L2 ^ 4 = 1 := by
        rw [mul_comm (S.tol h) (S.sched.barH h), hbt]; field_simp
      nlinarith [key, h4]
    exact le_of_mul_le_mul_right (by linarith [hlt]) hb
  apply le_of_sq_le_sq _ hrhs
  have hsq1 : (S.eta * Real.sqrt S.d1) ^ 2 = S.eta ^ 2 * S.d1 := by
    rw [mul_pow, Real.sq_sqrt hd1.le]
  have hsq2 : (S.eps h / S.L2) ^ 2 = S.eta * S.tol h / S.L2 ^ 2 := by
    rw [div_pow]
    congr 1
    exact S.sched.epsilon_sq h
  rw [hsq1, hsq2, le_div_iff₀ (by positivity : (0 : ℝ) < S.L2 ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left hmain hη.le]

/-- `40 K J² ≤ C_clip 𝔏₂` with `K = remainingDriftConst (1/32)`: the polynomial loss `J² ≤ 𝔏₁⁴` and
the absolute constant are absorbed by `𝔏₂ ≥ 𝔏₁^{32}` and `𝔏₁ ≥ 2C_clip ≥ 2 clipMin ≥ 10¹²`. -/
theorem lag_const_le (H : ClipHyp S) :
    40 * remainingDriftConst (1 / 32) * (S.J : ℝ) ^ 2 ≤ S.c.Cclip * S.L2 := by
  have hL1p := S.L1_pos
  have hJ1 : (0 : ℝ) ≤ (S.J : ℝ) := Nat.cast_nonneg _
  -- `J ≤ 𝔏₁²`
  have hJ : (S.J : ℝ) ≤ S.L1 ^ 2 := by
    have h1 := S.J_le
    have h2 := S.C0_le_L1
    nlinarith
  have hJsq : (S.J : ℝ) ^ 2 ≤ S.L1 ^ 4 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (S.J : ℝ)) hJ 2
    calc (S.J : ℝ) ^ 2 ≤ (S.L1 ^ 2) ^ 2 := this
      _ = S.L1 ^ 4 := by ring
  -- `𝔏₁ ≥ 10¹²`
  have hCclip := H.Cclip_ge_one
  have hL12 : (10 : ℝ) ^ 12 ≤ S.L1 := by
    have h1 := H.two_Cclip_le_L1
    have h2 := H.hClip
    unfold clipMin at h2
    norm_num at h2 ⊢
    linarith
  -- `40 K ≤ 10²⁰²`
  have hK := remainingDriftConst_32_le
  have h3400 : (3 : ℝ) ^ (400 : ℕ) ≤ 10 ^ (200 : ℕ) := by
    have e : (3 : ℝ) ^ (400 : ℕ) = (3 ^ (2 : ℕ)) ^ (200 : ℕ) := by rw [← pow_mul]
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) 200
  have hKnum : 40 * remainingDriftConst (1 / 32) ≤ 10 ^ (202 : ℕ) := by
    have e : (10 : ℝ) ^ (202 : ℕ) = 100 * 10 ^ (200 : ℕ) := by
      rw [show (202 : ℕ) = 2 + 200 from rfl, pow_add]; norm_num
    rw [e]
    have hgen : ∀ Z : ℝ, remainingDriftConst (1 / 32) ≤ Z → Z ≤ 100 * 10 ^ (200 : ℕ) / 40 →
        40 * remainingDriftConst (1 / 32) ≤ 100 * 10 ^ (200 : ℕ) := by
      intro Z h1 h2; linarith
    refine hgen _ hK ?_
    refine h3400.trans ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 40)]
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (n := 200)]
  -- `𝔏₁^{28} ≥ 10³³⁶ ≥ 10²⁰²`
  have hL28 : (10 : ℝ) ^ (202 : ℕ) ≤ S.L1 ^ (28 : ℕ) := by
    have h1 : ((10 : ℝ) ^ (12 : ℕ)) ^ (28 : ℕ) ≤ S.L1 ^ (28 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hL12) 28
    have e : ((10 : ℝ) ^ (12 : ℕ)) ^ (28 : ℕ) = 10 ^ (336 : ℕ) := by rw [← pow_mul]
    rw [e] at h1
    refine le_trans ?_ h1
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  -- combine
  have hKJ : 40 * remainingDriftConst (1 / 32) * (S.J : ℝ) ^ 2 ≤ S.L1 ^ (32 : ℕ) := by
    have hpos : (0 : ℝ) ≤ (S.J : ℝ) ^ 2 := by positivity
    have hL4 : (0 : ℝ) ≤ S.L1 ^ 4 := by positivity
    have e : S.L1 ^ (32 : ℕ) = S.L1 ^ (28 : ℕ) * S.L1 ^ 4 := by
      rw [← pow_add]
    rw [e]
    calc 40 * remainingDriftConst (1 / 32) * (S.J : ℝ) ^ 2
        ≤ 10 ^ (202 : ℕ) * (S.J : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hKnum hpos
      _ ≤ 10 ^ (202 : ℕ) * S.L1 ^ 4 := mul_le_mul_of_nonneg_left hJsq (by positivity)
      _ ≤ S.L1 ^ (28 : ℕ) * S.L1 ^ 4 := mul_le_mul_of_nonneg_right hL28 hL4
  have hL2 := L1_pow_thirtyTwo_le_L2 S
  have hL2p := S.L2_pos
  nlinarith [hKJ, hL2, hCclip]

/-- **`eq:coarse-lag-margin`.** The extra term of the unlagged `prop:remaining-drift` on a coarse
interval, with `K₀ = 16𝔡₁` and `Ω ≤ 4√𝔡₁ + ε_h`, fits in `R_h/8`. -/
theorem coarse_lag_margin (H : ClipHyp S) {h : ℝ} (hhi : h ≤ S.hC) :
    remainingDriftConst (1 / 32) * S.eta * (S.J : ℝ) ^ 2 * (4 * Real.sqrt S.d1 + S.eps h) ≤
      S.sched.clipRadius h / 8 := by
  have hL := S.L2_pos
  have hε := S.sched.epsilon_pos h
  have hη := S.sched.eta_pos
  have hJ1 : (0 : ℝ) ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hK : 0 ≤ remainingDriftConst (1 / 32) := remainingDriftConst_32_nonneg
  -- `η(4√𝔡₁ + ε_h) ≤ 5 ε_h/𝔏₂`
  have h1 := eta_sqrt_d1_le hhi
  have h2 : S.eta * S.eps h ≤ S.eps h / S.L2 := by
    have := S.sched.retainedCal_eta_le_inv_L2
    have h3 : S.eta * S.eps h ≤ (1 / S.L2) * S.eps h :=
      mul_le_mul_of_nonneg_right this hε.le
    calc S.eta * S.eps h ≤ (1 / S.L2) * S.eps h := h3
      _ = S.eps h / S.L2 := by ring
  have hstep : S.eta * (4 * Real.sqrt S.d1 + S.eps h) ≤ 5 * (S.eps h / S.L2) := by
    have e : S.eta * (4 * Real.sqrt S.d1 + S.eps h) =
        4 * (S.eta * Real.sqrt S.d1) + S.eta * S.eps h := by ring
    rw [e]; linarith
  -- the lag term is at most `5 K J² ε_h/𝔏₂`
  have hJ0 : (0 : ℝ) ≤ (S.J : ℝ) ^ 2 := by positivity
  have hcoef : 0 ≤ remainingDriftConst (1 / 32) * (S.J : ℝ) ^ 2 := by positivity
  have hmain : remainingDriftConst (1 / 32) * S.eta * (S.J : ℝ) ^ 2 *
      (4 * Real.sqrt S.d1 + S.eps h) ≤
      remainingDriftConst (1 / 32) * (S.J : ℝ) ^ 2 * (5 * (S.eps h / S.L2)) := by
    have e : remainingDriftConst (1 / 32) * S.eta * (S.J : ℝ) ^ 2 *
        (4 * Real.sqrt S.d1 + S.eps h) =
        remainingDriftConst (1 / 32) * (S.J : ℝ) ^ 2 *
          (S.eta * (4 * Real.sqrt S.d1 + S.eps h)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hstep hcoef
  refine hmain.trans ?_
  -- `5 K J² ε_h/𝔏₂ ≤ C_clip ε_h/8 ≤ R_h/8`
  have hconst := lag_const_le H
  have hclip : S.c.Cclip * S.eps h ≤ S.sched.clipRadius h := by
    have e : S.sched.clipRadius h =
        S.c.Cclip * (S.eps h + Real.sqrt (S.eta * h * S.L1) * S.tol h) := rfl
    rw [e]
    have hnn : 0 ≤ Real.sqrt (S.eta * h * S.L1) * S.tol h :=
      mul_nonneg (Real.sqrt_nonneg _) (S.sched.tolerance_pos h).le
    have := H.Cclip_ge_one
    nlinarith
  have hfinal : remainingDriftConst (1 / 32) * (S.J : ℝ) ^ 2 * (5 * (S.eps h / S.L2)) ≤
      S.c.Cclip * S.eps h / 8 := by
    have hpos : (0 : ℝ) < 8 * S.L2 := by positivity
    have erw : remainingDriftConst (1 / 32) * (S.J : ℝ) ^ 2 * (5 * (S.eps h / S.L2)) =
        (40 * remainingDriftConst (1 / 32) * (S.J : ℝ) ^ 2) * S.eps h / (8 * S.L2) := by
      field_simp; ring
    rw [erw, div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_right hconst hε.le]
  linarith [hfinal, hclip]

/-- `coarse_hclip` at `R_h/8` (the proof of `coarse_hclip` has a factor `72` of slack). -/
theorem coarse_hclip_eighth (H : ClipHyp S) (h : ℝ) :
    384 * (1 + 1 / Posterior.forwardMomentsExp (1 / 32)) *
      (S.eps h + Real.sqrt (S.eta * h * (3 * S.L1)) * (7584 * S.tol h)) ≤
      S.sched.clipRadius h / 8 := by
  set A := S.eps h with hA
  set B := Real.sqrt (S.eta * h * S.L1) * S.tol h with hB
  have hA0 : 0 ≤ A := (S.sched.epsilon_pos h).le
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (S.sched.tolerance_pos h).le
  have hs3 : Real.sqrt (S.eta * h * (3 * S.L1)) ≤ 2 * Real.sqrt (S.eta * h * S.L1) := by
    have : S.eta * h * (3 * S.L1) = 3 * (S.eta * h * S.L1) := by ring
    rw [this, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  rw [forwardMomentsExp_32]
  have hK : 0 ≤ 384 * (1 + 1 / (1 / 1536 : ℝ)) := by positivity
  have h1 : S.eps h + Real.sqrt (S.eta * h * (3 * S.L1)) * (7584 * S.tol h) ≤
      15168 * (A + B) := by
    have : Real.sqrt (S.eta * h * (3 * S.L1)) * (7584 * S.tol h) ≤
        2 * Real.sqrt (S.eta * h * S.L1) * (7584 * S.tol h) :=
      mul_le_mul_of_nonneg_right hs3 (by have := S.sched.tolerance_pos h; positivity)
    have e : 2 * Real.sqrt (S.eta * h * S.L1) * (7584 * S.tol h) = 15168 * B := by
      rw [hB]; ring
    nlinarith
  have h2 : clipMin * (A + B) ≤ S.sched.clipRadius h := by
    have : S.sched.clipRadius h = S.c.Cclip * (A + B) := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_right H.hClip (by linarith)
  calc _ ≤ 384 * (1 + 1 / (1 / 1536 : ℝ)) * (15168 * (A + B)) :=
        mul_le_mul_of_nonneg_left h1 hK
    _ ≤ clipMin * (A + B) / 8 := by unfold clipMin; nlinarith [add_nonneg hA0 hB0]
    _ ≤ _ := by linarith

/-- **The clipping premise of the unlagged corrector on a coarse interval.** The terms of
`eq:remaining-drift` that the retarded construction already had, plus the lag term `ηJ²Ω` of the
unlagged guiding trajectory, together fit in `R_h/4`. -/
theorem coarse_hclip_guiding (H : ClipHyp S) {h : ℝ} (hhi : h ≤ S.hC) :
    384 * (1 + 1 / Posterior.forwardMomentsExp (1 / 32)) *
        (S.eps h + Real.sqrt (S.eta * h * (3 * S.L1)) * (7584 * S.tol h)) +
      remainingDriftConst (1 / 32) * S.eta * (S.J : ℝ) ^ 2 *
        (4 * Real.sqrt S.d1 + S.eps h) ≤ S.sched.clipRadius h / 4 := by
  have h1 := coarse_hclip_eighth H h
  have h2 := coarse_lag_margin H hhi
  linarith

end Coarse

end SqrtDiffusion.Algorithm.V3ClaimAWire
