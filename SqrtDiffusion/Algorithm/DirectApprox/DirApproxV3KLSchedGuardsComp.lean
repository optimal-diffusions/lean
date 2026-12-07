import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsWire

/-! # Scalar guards of the v3 KL assembly for a general schedule: the exact-score comparison data of the completeness transfer

`docs/implementation/T5-v3-sched-guards.md`.  `exactCompSched` builds the multiplicative exact-score comparison data `DirKLExactCompMult` (`DirApproxV3KLEulerMultAsm`) for **every**
`S : DirApproxSchedData` (with `DirKLSchedCal S`), every `h_f ≤ h ≤ h_c`, from the *per-history* facts only (the exponential moment at the starting point, the covariance and mean displacement bounds
`B_x`, the forward KL bound `ε`, the auxiliary point targets and distances `r`): the scalar guards `hnumE, hnumA, hs1, mS, mE, mA, mK, hc, hK` and the choice `(c, K, R, δ_a)` are theorems of the schedule.

The range of the per-history parameters is

* `𝔏₂⁻³ ≤ B_x ≤ κ L_h/8000` (the covariance at the starting point is `≲` a small multiple of `κ L_h`, the critical value of the starting test: this is the manuscript's regime; the committed
  witness `DirApproxV3KLEulerMultWitness` had only `B_x ≤ 1`), `0 ≤ ε ≤ 1/(100 𝔏₂)`, `r² ≤ d₁`.

The critical factor `κ = S.X.κ` is a free parameter (no `κ = 1/4`): the guards use only `1/𝔏₁ ≤ κ ≤ 3/11` (`1/κ ≤ 𝔏₁` from `K_le_L1`); they are monotone in `κ` in the following sense: the
cap `B_x ≤ κ L_h/8000` is monotone increasing in `κ`, and every other guard holds for all `κ ∈ [1/𝔏₁, 3/11]` (`κ ≤ 1/64` included). -/

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox

theorem compShiftNum_mono {c K R δ δ' : ℝ} (h : CompShiftNum c K R δ) (h0 : 0 ≤ δ') (hle : δ' ≤ δ) :
    CompShiftNum c K R δ' where
  hc := h.hc
  hK := h.hK
  hR := h.hR
  hKR := h.hKR
  hradius := h.hradius
  hδR := (mul_le_mul_of_nonneg_right hle h.hR).trans h.hδR
  hδq := (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hle 2) h.hc.le).trans h.hδq

/-- **The abstract margin `mE`/`mA`**: `3 max(1,4B') + (√B' + 3 max(1,4B') d + E)² ≤ W/20` when `B' ≤ 12 b`, `b ≤ W/8000`, `d ≤ 1`, `(b d)² ≤ W/10⁹`, `E² ≤ W/1000`, `W ≥ 10⁵`. -/
theorem margin_abstract {b B' d E W : ℝ} (hb : 0 ≤ b) (hB0 : 0 ≤ B') (hB : B' ≤ 12 * b) (hbW : b ≤ W / 8000)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hbd : (b * d) ^ 2 ≤ W / 10 ^ 9) (hE0 : 0 ≤ E) (hE : E ^ 2 ≤ W / 1000)
    (hW : 10 ^ 5 ≤ W) :
    3 * max 1 (4 * B') + (Real.sqrt B' + 3 * max 1 (4 * B') * d + E) ^ 2 ≤ W / 20 := by
  have hM : max 1 (4 * B') ≤ 1 + 48 * b := max_le (by linarith) (by linarith)
  have hM1 : 1 ≤ max 1 (4 * B') := le_max_left _ _
  set M := max 1 (4 * B') with hMdef
  have hy : 3 * M * d ≤ 3 * d + 144 * (b * d) := by
    have := mul_le_mul_of_nonneg_right hM hd0
    nlinarith
  have hy0 : 0 ≤ 3 * M * d := by positivity
  have hy2 : (3 * M * d) ^ 2 ≤ 18 + 41472 * (b * d) ^ 2 := by
    have h1 : (3 * M * d) ^ 2 ≤ (3 * d + 144 * (b * d)) ^ 2 := pow_le_pow_left₀ hy0 hy 2
    have h2 : (3 * d + 144 * (b * d)) ^ 2 ≤ 2 * (3 * d) ^ 2 + 2 * (144 * (b * d)) ^ 2 := by
      nlinarith [sq_nonneg (3 * d - 144 * (b * d))]
    nlinarith
  have hs0 := Real.sqrt_nonneg B'
  have hs2 : Real.sqrt B' ^ 2 = B' := Real.sq_sqrt hB0
  have h3 : (Real.sqrt B' + 3 * M * d + E) ^ 2 ≤ 3 * (B' + (3 * M * d) ^ 2 + E ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt B' - 3 * M * d), sq_nonneg (Real.sqrt B' - E), sq_nonneg (3 * M * d - E)]
  have hbd' : 41472 * (b * d) ^ 2 ≤ 41472 * (W / 10 ^ 9) := mul_le_mul_of_nonneg_left hbd (by norm_num)
  nlinarith

theorem log_cG : 0 ≤ Real.log (4 / (1 / 2880 : ℝ)) ∧ Real.log (4 / (1 / 2880 : ℝ)) ≤ 23 :=
  log_four_div_le (by norm_num) le_rfl

/-- The constants of `CompShiftNum`: `c = 1/2880`, `K = 6545 d₁`, `R² = (2/c)(K + 1 + log(4/c))`. -/
def KG (S : DirApproxSchedData) : ℝ := 6545 * S.d1
def RG (S : DirApproxSchedData) : ℝ := Real.sqrt (2 / (1 / 2880 : ℝ) * (KG S + 1 + Real.log (4 / (1 / 2880 : ℝ))))

theorem KG_ge (S : DirApproxSchedData) : 6545 ≤ KG S := by
  unfold KG; have := one_le_d1 S; nlinarith

theorem RG_sq (S : DirApproxSchedData) : RG S ^ 2 = 2 / (1 / 2880 : ℝ) * (KG S + 1 + Real.log (4 / (1 / 2880 : ℝ))) := by
  have hl := log_cG
  have hK := KG_ge S
  unfold RG
  rw [Real.sq_sqrt]
  exact mul_nonneg (by norm_num) (by linarith [hl.1])

theorem RG_sq_le (S : DirApproxSchedData) : RG S ^ 2 ≤ 5760 * 6569 * S.d1 := by
  have hl := log_cG
  have hd1 := one_le_d1 S
  rw [RG_sq]
  have e : 2 / (1 / 2880 : ℝ) = 5760 := by norm_num
  rw [e]
  unfold KG
  nlinarith

theorem one_le_RG (S : DirApproxSchedData) : 1 ≤ RG S := by
  have h1 := RG_sq S
  have h2 := KG_ge S
  have hl := log_cG
  have e : 2 / (1 / 2880 : ℝ) = 5760 := by norm_num
  have : 1 ≤ RG S ^ 2 := by rw [h1, e]; nlinarith [hl.1]
  have hR0 : 0 ≤ RG S := Real.sqrt_nonneg _
  nlinarith

section Comp

variable {S : DirApproxSchedData} {h : ℝ} (G : DirKLSchedCal S) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include G hlo hhi

/-- `δ_a = (6 + 10 C_* e^{c_ρ} J²) h ε_n`. -/
def Da (S : DirApproxSchedData) (h : ℝ) : ℝ := Dcoef S * h * S.epsN h

omit G hlo hhi in
theorem Da_eq (S : DirApproxSchedData) (h : ℝ) :
    Da S h = (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * h * S.epsN h := rfl

theorem Da_nonneg' : 0 ≤ Da S h := by
  unfold Da
  have := Dcoef_nonneg S; have := h_pos hlo hhi; have := S.epsN_nonneg h
  positivity

theorem Da_eq_U : Da S h = Dcoef S * (h * S.epsN h) := by unfold Da; ring

theorem DaR_sq_le : (Da S h * RG S) ^ 2 ≤ 1e-60 := by
  have hUd := U_sq_d1 hlo hhi
  have hL2 := S.L2_pos
  have hL2h := L2_huge S
  have hD := Dcoef_le_L2 S
  have hD0 := Dcoef_nonneg S
  have hU0 := U_nonneg hlo hhi
  have hR2 := RG_sq_le S
  have hd1 := one_le_d1 S
  rw [Da_eq_U G hlo hhi]
  have e1 : (Dcoef S * (h * S.epsN h) * RG S) ^ 2 = Dcoef S ^ 2 * (h * S.epsN h) ^ 2 * RG S ^ 2 := by ring
  rw [e1]
  have h1 : Dcoef S ^ 2 ≤ (130 * S.L2) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  have h2 : Dcoef S ^ 2 * (h * S.epsN h) ^ 2 * RG S ^ 2 ≤
      (130 * S.L2) ^ 2 * (h * S.epsN h) ^ 2 * (5760 * 6569 * S.d1) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hR2 (by positivity) (by positivity)
  refine h2.trans ?_
  have e2 : (130 * S.L2) ^ 2 * (h * S.epsN h) ^ 2 * (5760 * 6569 * S.d1) =
      (130 ^ 2 * 5760 * 6569 * S.L2 ^ 2) * (S.d1 * (h * S.epsN h) ^ 2) := by ring
  rw [e2]
  have h3 : (130 ^ 2 * 5760 * 6569 * S.L2 ^ 2) * (S.d1 * (h * S.epsN h) ^ 2) ≤
      (130 ^ 2 * 5760 * 6569 * S.L2 ^ 2) * (1 / S.L2 ^ 13) := mul_le_mul_of_nonneg_left hUd (by positivity)
  refine h3.trans ?_
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  have h11 : (10 : ℝ) ^ 100 ≤ S.L2 ^ 11 := by
    have : S.L2 ≤ S.L2 ^ 11 := pow_ge_self S.L2 (by linarith) 11 (by norm_num)
    linarith
  have e3 : S.L2 ^ 13 = S.L2 ^ 2 * S.L2 ^ 11 := by ring
  rw [e3]
  have : (130 ^ 2 * 5760 * 6569 : ℝ) ≤ 1e-60 * 10 ^ 100 := by norm_num
  nlinarith [sq_nonneg S.L2, mul_le_mul_of_nonneg_left h11 (sq_nonneg S.L2)]

theorem Da_sq_le : Da S h ^ 2 ≤ 1e-60 := by
  have hh := DaR_sq_le G hlo hhi
  have h1 := one_le_RG S
  have hD := Da_nonneg' G hlo hhi
  have : Da S h ≤ Da S h * RG S := by nlinarith
  have : Da S h ^ 2 ≤ (Da S h * RG S) ^ 2 := pow_le_pow_left₀ hD this 2
  linarith

theorem compShift_Da : CompShiftNum (1 / 2880) (KG S) (RG S) (Da S h) where
  hc := by norm_num
  hK := by have := KG_ge S; linarith
  hR := Real.sqrt_nonneg _
  hKR := by
    rw [RG_sq]
    have := log_cG
    have hK := KG_ge S
    have e : 2 / (1 / 2880 : ℝ) = 5760 := by norm_num
    rw [e]; nlinarith [this.1]
  hradius := by
    rw [RG_sq]
    apply le_of_eq
    field_simp
  hδR := by
    have hh := DaR_sq_le G hlo hhi
    have hz0 : 0 ≤ Da S h * RG S := mul_nonneg (Da_nonneg' G hlo hhi) (Real.sqrt_nonneg _)
    have hv : Da S h * RG S ≤ 1e-30 := by
      apply le_of_sq_le_sq _ (by norm_num)
      nlinarith
    have hlog2 := Real.log_two_gt_d9
    unfold eulerTiltCommonRadius
    show _ ≤ min (Real.log 2) (min 1 (min ((1 / 2880 : ℝ) / 2304) (Real.sqrt (1 / 2880) / 768)))
    refine le_min (by linarith) (le_min (by linarith) (le_min (by norm_num; linarith) ?_))
    have hs : (1 / 2880 : ℝ) ≤ Real.sqrt (1 / 2880) := by
      calc (1 / 2880 : ℝ) = Real.sqrt ((1 / 2880) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 / 2880) := Real.sqrt_le_sqrt (by norm_num)
    have : (1 / 2880 : ℝ) / 2304 ≤ Real.sqrt (1 / 2880) / 768 := by linarith
    refine le_trans ?_ this
    norm_num
    linarith
  hδq := by
    have h := Da_sq_le G hlo hhi
    rw [div_le_one (by norm_num)]
    linarith

theorem hnumE_sched : CompShiftNum (1 / 2880) (KG S) (RG S) (6 * h * S.Ec h) :=
  compShiftNum_mono (compShift_Da G hlo hhi)
    (by have := h_pos hlo hhi; have := S.Ec_nonneg h; positivity) (by
      have h1 := Ec_le_epsN' hlo hhi G
      have hh := h_pos hlo hhi
      have h2 : 6 * h * S.Ec h ≤ 6 * h * S.epsN h := by gcongr
      refine h2.trans ?_
      have h6 := one_le_Dcoef S
      have hU := U_nonneg hlo hhi
      unfold Da
      nlinarith)

theorem hs1_sched : (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ Posterior.forwardMomentsExp (1 / 32) / 2 := by
  rw [fme32]
  have hh := h_pos hlo hhi
  obtain ⟨-, -, -, h36, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hL := h_le_inv hlo hhi
  have hL2 := L2_huge S
  have h7 : S.L2 ≤ S.L2 ^ 7 := pow_ge_self S.L2 (by linarith) 7 (by norm_num)
  have : h ^ 2 ≤ 1 / 10 ^ 100 := by
    have h1 : h ^ 2 ≤ (1 / S.L2 ^ 7) ^ 2 := pow_le_pow_left₀ hh.le hL 2
    have h2 : (1 / S.L2 ^ 7) ^ 2 ≤ 1 / 10 ^ 100 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (10:ℝ) ^ 100 ≤ S.L2 ^ 7 := hL2.trans h7
      nlinarith [pow_pos (show (0:ℝ) < S.L2 by linarith) 7]
    linarith
  nlinarith

/-- `κ ≥ 1/𝔏₁` and the size of `κ L_h`. -/
theorem kappa_tol_ge : 10 ^ 5 ≤ S.X.κ * S.tol h := by
  have hk := inv_kappa_le S
  have hκ := S.X.κ_pos
  have ht := tol_ge hlo hhi
  have hL2 := L2_huge S
  have hM := hM_big S
  have hL1 := S.L1_ge
  have h1 : 1 ≤ S.L1 * S.X.κ := by
    have : 1 / S.X.κ * S.X.κ ≤ S.L1 * S.X.κ := mul_le_mul_of_nonneg_right hk hκ.le
    rwa [one_div, inv_mul_cancel₀ hκ.ne'] at this
  -- κ L_h ≥ L_h/L1 ≥ L2³/L1
  have h2 : S.L2 ^ 3 ≤ S.tol h := ht
  have h3 : S.L2 ^ 3 ≥ 10 ^ 5 * S.L1 := by
    have : S.L2 ^ 3 = S.L2 * S.L2 ^ 2 := by ring
    have hL2sq : (10 : ℝ) ^ 200 ≤ S.L2 ^ 2 := by nlinarith
    nlinarith
  have hT0 : 0 < S.tol h := S.tol_pos h
  have : S.L1 * (S.X.κ * S.tol h) ≥ S.tol h := by nlinarith
  by_contra hcon
  push Not at hcon
  have : S.L1 * (S.X.κ * S.tol h) < S.L1 * 10 ^ 5 := mul_lt_mul_of_pos_left hcon S.L1_pos
  nlinarith

theorem Ec_sq_kappa : S.Ec h ^ 2 ≤ S.X.κ * S.tol h / 1000 := by
  have h1 := Ec_sq_le_tol hlo hhi
  have hk := inv_kappa_le S
  have hκ := S.X.κ_pos
  have hL1 := S.L1_ge
  have hM := hM_big S
  have hL2 := L2_huge S
  have hT0 : 0 < S.tol h := S.tol_pos h
  have h3 : 1000 * S.L1 ≤ S.L2 ^ 3 := by
    have : S.L2 ^ 3 = S.L2 * S.L2 ^ 2 := by ring
    have hL2sq : (10 : ℝ) ^ 200 ≤ S.L2 ^ 2 := by nlinarith
    nlinarith
  have hkl : 1 ≤ S.L1 * S.X.κ := by
    have : 1 / S.X.κ * S.X.κ ≤ S.L1 * S.X.κ := mul_le_mul_of_nonneg_right hk hκ.le
    rwa [one_div, inv_mul_cancel₀ hκ.ne'] at this
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : S.tol h ≤ S.X.κ * S.tol h / 1000 * S.L2 ^ 3 := by
    have hh : S.X.κ * S.tol h / 1000 * S.L2 ^ 3 ≥ S.X.κ * S.tol h / 1000 * (1000 * S.L1) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have : S.X.κ * S.tol h / 1000 * (1000 * S.L1) = (S.L1 * S.X.κ) * S.tol h := by ring
    nlinarith
  exact this

/-- `(b d)² ≤ κ L_h /10⁹` for `b ≤ κ L_h/8000` and `L_h d` with `(L_h d)² ≤ L_h/𝔏₂⁶`. -/
theorem bd_bound {b d : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ S.X.κ * S.tol h / 8000) (hd0 : 0 ≤ d)
    (hTd : (S.tol h * d) ^ 2 ≤ S.tol h / S.L2 ^ 6) : (b * d) ^ 2 ≤ S.X.κ * S.tol h / 10 ^ 9 := by
  have hκ := S.X.κ_pos
  have hκ1 : S.X.κ ≤ 1 := by linarith [S.X.κ_le]
  have hT0 := S.tol_pos h
  have hL2 := L2_huge S
  have h6 : (10 : ℝ) ^ 100 ≤ S.L2 ^ 6 := by
    have : S.L2 ≤ S.L2 ^ 6 := pow_ge_self S.L2 (by linarith) 6 (by norm_num)
    linarith
  have h1 : b * d ≤ (S.X.κ / 8000) * (S.tol h * d) := by
    have := mul_le_mul_of_nonneg_right hb hd0
    calc b * d ≤ S.X.κ * S.tol h / 8000 * d := this
      _ = (S.X.κ / 8000) * (S.tol h * d) := by ring
  have h2 : (b * d) ^ 2 ≤ ((S.X.κ / 8000) * (S.tol h * d)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : ((S.X.κ / 8000) * (S.tol h * d)) ^ 2 = S.X.κ ^ 2 / 6.4e7 * (S.tol h * d) ^ 2 := by ring
  rw [h3] at h2
  have h4 : S.X.κ ^ 2 / 6.4e7 * (S.tol h * d) ^ 2 ≤ S.X.κ ^ 2 / 6.4e7 * (S.tol h / S.L2 ^ 6) :=
    mul_le_mul_of_nonneg_left hTd (by positivity)
  refine h2.trans (h4.trans ?_)
  have h5 : S.tol h / S.L2 ^ 6 ≤ S.tol h / 10 ^ 100 := div_le_div_of_nonneg_left hT0.le (by norm_num) h6
  have h6' : S.X.κ ^ 2 ≤ S.X.κ := by nlinarith
  calc S.X.κ ^ 2 / 6.4e7 * (S.tol h / S.L2 ^ 6) ≤ S.X.κ / 6.4e7 * (S.tol h / 10 ^ 100) := by
        apply mul_le_mul (div_le_div_of_nonneg_right h6' (by norm_num)) h5 (by positivity) (by positivity)
    _ ≤ S.X.κ * S.tol h / 10 ^ 9 := by
        have : S.X.κ / 6.4e7 * (S.tol h / 10 ^ 100) = (S.X.κ * S.tol h) / (6.4e7 * 10 ^ 100) := by
          field_simp
        rw [this]
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        norm_num

theorem tolEc_sq : (S.tol h * (6 * h * S.Ec h)) ^ 2 ≤ S.tol h / S.L2 ^ 6 := by
  have e := h_mul_tol hlo hhi
  have hE2 := Ec_sq_le_tol hlo hhi
  have hL2 := L2_huge S
  have hT0 := S.tol_pos h
  have hE0 := S.Ec_nonneg h
  have e1 : S.tol h * (6 * h * S.Ec h) = 6 * (h * S.tol h) * S.Ec h := by ring
  rw [e1, e]
  have e2 : (6 * (1 / S.L2 ^ 4) * S.Ec h) ^ 2 = 36 * S.Ec h ^ 2 / S.L2 ^ 8 := by field_simp; ring
  rw [e2]
  have h3 : 36 * S.Ec h ^ 2 / S.L2 ^ 8 ≤ 36 * (S.tol h / S.L2 ^ 3) / S.L2 ^ 8 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine h3.trans ?_
  have e3 : 36 * (S.tol h / S.L2 ^ 3) / S.L2 ^ 8 = 36 * S.tol h / S.L2 ^ 11 := by field_simp
  rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : S.L2 ^ 11 = S.L2 ^ 6 * S.L2 ^ 5 := by ring
  have h6 : (36 : ℝ) ≤ S.L2 ^ 5 := by
    have : S.L2 ≤ S.L2 ^ 5 := pow_ge_self S.L2 (by linarith) 5 (by norm_num)
    linarith
  rw [h5]
  nlinarith [mul_pos hT0 (pow_pos (show (0:ℝ) < S.L2 by linarith) 6)]

theorem tolDa_sq : (S.tol h * Da S h) ^ 2 ≤ S.tol h / S.L2 ^ 6 := by
  have e := h_mul_tol hlo hhi
  have hep := epsN_sq hlo hhi
  have hL2 := L2_huge S
  have hT0 := S.tol_pos h
  have hD := Dcoef_le_L2 S
  have hD0 := Dcoef_nonneg S
  have he0 := S.epsN_nonneg h
  have e1 : S.tol h * Da S h = (h * S.tol h) * Dcoef S * S.epsN h := by unfold Da; ring
  rw [e1, e]
  have e2 : (1 / S.L2 ^ 4 * Dcoef S * S.epsN h) ^ 2 = Dcoef S ^ 2 * S.epsN h ^ 2 / S.L2 ^ 8 := by field_simp
  rw [e2]
  have h1 : Dcoef S ^ 2 ≤ (130 * S.L2) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  have h2 : Dcoef S ^ 2 * S.epsN h ^ 2 ≤ (130 * S.L2) ^ 2 * (S.tol h / S.L2) :=
    mul_le_mul h1 hep (by positivity) (by positivity)
  have h3 : Dcoef S ^ 2 * S.epsN h ^ 2 / S.L2 ^ 8 ≤ (130 * S.L2) ^ 2 * (S.tol h / S.L2) / S.L2 ^ 8 :=
    div_le_div_of_nonneg_right h2 (by positivity)
  refine h3.trans ?_
  have e3 : (130 * S.L2) ^ 2 * (S.tol h / S.L2) / S.L2 ^ 8 = 16900 * S.tol h / S.L2 ^ 7 := by field_simp; norm_num
  rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
  have e4 : S.L2 ^ 7 = S.L2 ^ 6 * S.L2 := by ring
  rw [e4]
  have : (16900 : ℝ) ≤ S.L2 := by linarith
  nlinarith [mul_pos hT0 (pow_pos (show (0:ℝ) < S.L2 by linarith) 6)]

/-- `γ̄ R*(B_x) ≤ 1` for every `B_x ≥ 𝔏₂⁻³`: `γ̄ ≤ 18 h²`, `R* ≤ 6144 (6160 𝔡₁ + 6144 𝔏₂³)`, `h² 𝔡₁ ≤ 𝔏₂⁻⁷`, `h ≤ 𝔏₂⁻⁷`. -/
theorem gM_le (Bx : ℝ) (hlo' : 1 / S.L2 ^ 3 ≤ Bx) :
    (Real.exp (3 * h) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx)))) ≤ 1 := by
  have hh := h_pos hlo hhi
  have hs := h_small hlo hhi
  obtain ⟨-, -, -, h36, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hd1 := one_le_d1 S
  have hL2 := L2_huge S
  have hL2p : 0 < S.L2 := S.L2_pos
  have hBpos : 0 < Bx := lt_of_lt_of_le (by positivity) hlo'
  have hg : (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ 18 * h ^ 2 := by nlinarith
  have hlog : Real.log (4 / (1 / 1536 * Bx)) ≤ 6144 * S.L2 ^ 3 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 4 / (1 / 1536 * Bx) by positivity)
    have h2 : 4 / (1 / 1536 * Bx) ≤ 6144 * S.L2 ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 1 ≤ S.L2 ^ 3 * Bx := by
        have := mul_le_mul_of_nonneg_left hlo' (pow_pos hL2p 3).le
        have e : S.L2 ^ 3 * (1 / S.L2 ^ 3) = 1 := by field_simp
        linarith
      nlinarith
    linarith
  have hmax : max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))) ≤ 6160 * S.d1 + 6144 * S.L2 ^ 3 := by
    refine max_le (by positivity) ?_
    nlinarith
  have hmax0 : 0 ≤ max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))) := le_max_left _ _
  have hu : 1 / S.L2 ^ 7 ≤ 1 / 10 ^ 100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : S.L2 ≤ S.L2 ^ 7 := pow_ge_self S.L2 (by linarith) 7 (by norm_num)
    linarith
  have hsd : h ^ 2 * S.d1 ≤ 1 / S.L2 ^ 7 := by
    have h2 := S.sched.retainedCal_h_sq_mul_d2_le hh.le hhi
    have hd12 : S.d1 ≤ S.d2 := by rw [S.d2_eq]; nlinarith
    have : h ^ 2 * S.d1 ≤ h ^ 2 * S.d2 := mul_le_mul_of_nonneg_left hd12 (by positivity)
    refine (this.trans h2).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hh7 := h_le_inv hlo hhi
  have hhh : h ^ 2 * S.L2 ^ 3 ≤ 1 / S.L2 ^ 7 := by
    have h1 : h ^ 2 ≤ (1 / S.L2 ^ 7) ^ 2 := pow_le_pow_left₀ hh.le hh7 2
    have h2 : (1 / S.L2 ^ 7) ^ 2 * S.L2 ^ 3 = 1 / S.L2 ^ 11 := by field_simp
    have h3 : 1 / S.L2 ^ 11 ≤ 1 / S.L2 ^ 7 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    calc h ^ 2 * S.L2 ^ 3 ≤ (1 / S.L2 ^ 7) ^ 2 * S.L2 ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 / S.L2 ^ 7 := by rw [h2]; exact h3
  have hR : 4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))) ≤
      6144 * (6160 * S.d1 + 6144 * S.L2 ^ 3) := by
    have : 4 / (1 / 1536 : ℝ) = 6144 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left hmax (by norm_num)
  have h1 : (Real.exp (3 * h) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx)))) ≤
      (18 * h ^ 2) * (6144 * (6160 * S.d1 + 6144 * S.L2 ^ 3)) :=
    mul_le_mul hg hR (by positivity) (by positivity)
  refine h1.trans ?_
  have e : (18 * h ^ 2) * (6144 * (6160 * S.d1 + 6144 * S.L2 ^ 3)) =
      18 * 6144 * 6160 * (h ^ 2 * S.d1) + 18 * 6144 * 6144 * (h ^ 2 * S.L2 ^ 3) := by ring
  rw [e]
  have h2 : 18 * 6144 * 6160 * (h ^ 2 * S.d1) ≤ 18 * 6144 * 6160 * (1 / S.L2 ^ 7) :=
    mul_le_mul_of_nonneg_left hsd (by norm_num)
  have h3 : 18 * 6144 * 6144 * (h ^ 2 * S.L2 ^ 3) ≤ 18 * 6144 * 6144 * (1 / S.L2 ^ 7) :=
    mul_le_mul_of_nonneg_left hhh (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 18 * 6144 * 6160 + 18 * 6144 * 6144)]

theorem cEFM_eq (Bx ε : ℝ) : compEulerFamilyBoundMult (klSched S h).κ (klSched S h).K0 h Bx ε =
    Real.exp ε * (Real.exp ((Real.exp (3 * h) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))))) * Bx + Bx) := by
  show compEulerFamilyBoundMult (1 / 32) (16 * S.d1) h Bx ε = _
  unfold compEulerFamilyBoundMult klEulerMultBound klEulerRstar
  rw [fme32, fmc32]

/-- **`mE` for the multiplicative bound, for every schedule and `B_x ∈ [𝔏₂⁻³, κ L_h/8000]`, `ε ∈ [0, 1]`**. -/
theorem mE_sched (Bx ε : ℝ) (hlo' : 1 / S.L2 ^ 3 ≤ Bx) (hBx1 : Bx ≤ S.X.κ * S.tol h / 8000)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    3 * max 1 (4 * compEulerFamilyBoundMult (klSched S h).κ (klSched S h).K0 h Bx ε) +
      (Real.sqrt (compEulerFamilyBoundMult (klSched S h).κ (klSched S h).K0 h Bx ε) +
        3 * max 1 (4 * compEulerFamilyBoundMult (klSched S h).κ (klSched S h).K0 h Bx ε) * (6 * h * S.Ec h) +
          S.Ec h) ^ 2 ≤ (schedParams S h).κmom * (schedParams S h).L / 20 := by
  have hL := S.L2_pos
  have hBpos : 0 < Bx := lt_of_lt_of_le (by positivity) hlo'
  have hg := gM_le G hlo hhi Bx hlo'
  have hexpg : Real.exp ((Real.exp (3 * h) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))))) ≤ 3 := by
    have h1 := Real.exp_le_exp.mpr hg
    have := Real.exp_one_lt_d9; linarith
  have hexpe : Real.exp ε ≤ 3 := by
    have h1 := Real.exp_le_exp.mpr hε1
    have := Real.exp_one_lt_d9; linarith
  have hexp0 := Real.exp_pos ε
  rw [cEFM_eq G hlo hhi]
  set X := Real.exp ((Real.exp (3 * h) - 1) ^ 2 / 2 *
      (4 / (1 / 1536 : ℝ) * max 0 (385 * (16 * S.d1) + Real.log (4 / (1 / 1536 * Bx))))) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hinner : X * Bx + Bx ≤ 4 * Bx := by nlinarith
  have hB : Real.exp ε * (X * Bx + Bx) ≤ 12 * Bx := by nlinarith
  have hB0 : 0 ≤ Real.exp ε * (X * Bx + Bx) := by positivity
  have hW := kappa_tol_ge G hlo hhi
  have hE0 := S.Ec_nonneg h
  have hE2 := Ec_sq_kappa G hlo hhi
  have hTd : (S.tol h * (6 * h * S.Ec h)) ^ 2 ≤ S.tol h / S.L2 ^ 6 := tolEc_sq G hlo hhi
  have hd0 : 0 ≤ 6 * h * S.Ec h := by have := h_pos hlo hhi; positivity
  have hd1 : 6 * h * S.Ec h ≤ 1 := by
    have h1 := Ec_le_epsN' hlo hhi G
    have hh := h_pos hlo hhi
    have h2 : 6 * h * S.Ec h ≤ 6 * (h * S.epsN h) := by nlinarith
    have h3 := U_le hlo hhi
    have hL2h := L2_huge S
    have h4 : 1 / S.L2 ^ 6 ≤ 1 / 10 ^ 100 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : S.L2 ≤ S.L2 ^ 6 := pow_ge_self S.L2 (by linarith) 6 (by norm_num)
      linarith
    nlinarith
  have hbd := bd_bound G hlo hhi hBpos.le hBx1 hd0 hTd
  have := margin_abstract (b := Bx) (B' := Real.exp ε * (X * Bx + Bx)) (d := 6 * h * S.Ec h) (E := S.Ec h)
    (W := S.X.κ * S.tol h) hBpos.le hB0 hB hBx1 hd0 hd1 hbd hE0 hE2 (by linarith)
  exact this

/-- **`mA`** (and the same for every starting point certificate): `3 max(1,4B_x) + (√B_x + 3 max(1,4B_x) δ_a + E_c)² ≤ κ L_h/20`. -/
theorem mA_sched (Bx : ℝ) (hBx0 : 0 < Bx) (hBx1 : Bx ≤ S.X.κ * S.tol h / 8000) :
    3 * max 1 (4 * Bx) + (Real.sqrt Bx + 3 * max 1 (4 * Bx) * Da S h + S.Ec h) ^ 2 ≤
      (schedParams S h).κmom * (schedParams S h).L / 20 := by
  have hW := kappa_tol_ge G hlo hhi
  have hE0 := S.Ec_nonneg h
  have hE2 := Ec_sq_kappa G hlo hhi
  have hTd := tolDa_sq G hlo hhi
  have hd0 := Da_nonneg' G hlo hhi
  have hd1 : Da S h ≤ 1 := by
    have h1 := Da_sq_le G hlo hhi
    nlinarith
  have hbd := bd_bound G hlo hhi hBx0.le hBx1 hd0 hTd
  exact margin_abstract (b := Bx) (B' := Bx) (d := Da S h) (E := S.Ec h) (W := S.X.κ * S.tol h) hBx0.le hBx0.le
    (by linarith) hBx1 hd0 hd1 hbd hE0 hE2 (by linarith)

/-- **`mS`**: `B_x ≤ κ L_h/4`. -/
theorem mS_sched (Bx : ℝ) (hBx0 : 0 < Bx) (hBx1 : Bx ≤ S.X.κ * S.tol h / 8000) :
    Bx ≤ (schedParams S h).κmom * (schedParams S h).L / 4 := by
  have hW := kappa_tol_ge G hlo hhi
  show Bx ≤ S.X.κ * S.tol h / 4
  linarith

/-- **`mK`**: `ε + 12 h E_c √B_x + 108 max(1,4B_x) h² E_c² ≤ 1/(8 𝔏₂)` for `ε ≤ 1/(100 𝔏₂)`, `B_x ≤ κ L_h/8000`. -/
theorem mK_sched (Bx ε : ℝ) (hBx0 : 0 < Bx) (hBx1 : Bx ≤ S.X.κ * S.tol h / 8000) (hε1 : ε ≤ 1 / (100 * S.L2)) :
    ε + 12 * h * S.Ec h * Real.sqrt Bx + 108 * max 1 (4 * Bx) * h ^ 2 * S.Ec h ^ 2 ≤ 1 / (8 * S.L2) := by
  have hL := S.L2_pos
  have hL2h := L2_huge S
  have hM := hM_big S
  have hL1 := S.L1_ge
  have hh := h_pos hlo hhi
  have hE0 := S.Ec_nonneg h
  have hUd := U_sq_d2 hlo hhi
  have hEe := Ec_le_epsN' hlo hhi G
  have hBd : Bx ≤ S.d2 := by
    have h1 := tol_le_d2 hlo hhi
    have hκ1 : S.X.κ ≤ 1 := by linarith [S.X.κ_le]
    have hT0 := S.tol_pos h
    have : S.X.κ * S.tol h ≤ S.tol h := by nlinarith
    linarith
  have hu0 : 0 ≤ h * S.Ec h := by positivity
  have hu2 : (h * S.Ec h) ^ 2 ≤ (h * S.epsN h) ^ 2 := pow_le_pow_left₀ hu0 (by nlinarith) 2
  have hdu : S.d2 * (h * S.Ec h) ^ 2 ≤ S.L1 ^ 2 / S.L2 ^ 13 :=
    (mul_le_mul_of_nonneg_left hu2 S.d2_pos.le).trans hUd
  have hBu : Bx * (h * S.Ec h) ^ 2 ≤ S.L1 ^ 2 / S.L2 ^ 13 :=
    (mul_le_mul_of_nonneg_right hBd (by positivity)).trans hdu
  have hu2s : (h * S.Ec h) ^ 2 ≤ 1 / S.L2 ^ 13 := by
    have := U_sq_le hlo hhi
    exact hu2.trans this
  -- the three terms
  have hL2_11 : 147456 * S.L1 ^ 2 ≤ S.L2 ^ 11 := by
    have h1 : S.L1 ^ 2 * S.L1 ^ 22 = S.L1 ^ 24 := by ring
    have h8 := S.L1_pow_eight_le_L2
    have h2 : S.L1 ^ 24 ≤ S.L2 ^ 3 := by
      calc S.L1 ^ 24 = (S.L1 ^ 8) ^ 3 := by ring
        _ ≤ S.L2 ^ 3 := pow_le_pow_left₀ (by positivity) h8 3
    have h3 : S.L2 ^ 11 = S.L2 ^ 3 * S.L2 ^ 8 := by ring
    have h4 : (147456 : ℝ) * S.L1 ^ 2 ≤ S.L1 ^ 24 := by
      have : (104 : ℝ) ^ 22 ≤ S.L1 ^ 22 := pow_le_pow_left₀ (by norm_num) hL1 22
      have h5 : (147456 : ℝ) ≤ 104 ^ 22 := by norm_num
      nlinarith [sq_nonneg S.L1]
    have h6 : S.L2 ^ 3 ≤ S.L2 ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have t2 : 12 * h * S.Ec h * Real.sqrt Bx ≤ 1 / (32 * S.L2) := by
    have e : 12 * h * S.Ec h * Real.sqrt Bx = 12 * (h * S.Ec h) * Real.sqrt Bx := by ring
    rw [e]
    have h0 : 0 ≤ 12 * (h * S.Ec h) * Real.sqrt Bx := by positivity
    apply le_of_sq_le_sq _ (by positivity)
    have e2 : (12 * (h * S.Ec h) * Real.sqrt Bx) ^ 2 = 144 * (Bx * (h * S.Ec h) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hBx0.le]; ring
    rw [e2, div_pow, one_pow, show (32 * S.L2) ^ 2 = 32 ^ 2 * S.L2 ^ 2 by ring]
    have h1 : 144 * (Bx * (h * S.Ec h) ^ 2) ≤ 144 * (S.L1 ^ 2 / S.L2 ^ 13) :=
      mul_le_mul_of_nonneg_left hBu (by norm_num)
    refine h1.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have e3 : S.L2 ^ 13 = S.L2 ^ 2 * S.L2 ^ 11 := by ring
    rw [e3]
    nlinarith [sq_nonneg S.L2, mul_le_mul_of_nonneg_left hL2_11 (sq_nonneg S.L2)]
  have t3 : 108 * max 1 (4 * Bx) * h ^ 2 * S.Ec h ^ 2 ≤ 1 / (32 * S.L2) := by
    have hmax : max 1 (4 * Bx) ≤ 1 + 4 * Bx := max_le (by linarith) (by linarith)
    have e : 108 * max 1 (4 * Bx) * h ^ 2 * S.Ec h ^ 2 = 108 * max 1 (4 * Bx) * (h * S.Ec h) ^ 2 := by ring
    rw [e]
    have h1 : 108 * max 1 (4 * Bx) * (h * S.Ec h) ^ 2 ≤ 108 * (1 + 4 * Bx) * (h * S.Ec h) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num)) (by positivity)
    have h2 : 108 * (1 + 4 * Bx) * (h * S.Ec h) ^ 2 = 108 * (h * S.Ec h) ^ 2 + 432 * (Bx * (h * S.Ec h) ^ 2) := by ring
    have h3 : 108 * (h * S.Ec h) ^ 2 + 432 * (Bx * (h * S.Ec h) ^ 2) ≤ 108 * (1 / S.L2 ^ 13) + 432 * (S.L1 ^ 2 / S.L2 ^ 13) :=
      add_le_add (mul_le_mul_of_nonneg_left hu2s (by norm_num)) (mul_le_mul_of_nonneg_left hBu (by norm_num))
    refine h1.trans ((h2.le.trans h3).trans ?_)
    have e3 : 108 * (1 / S.L2 ^ 13) + 432 * (S.L1 ^ 2 / S.L2 ^ 13) = (108 + 432 * S.L1 ^ 2) / S.L2 ^ 13 := by ring
    rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
    have e4 : S.L2 ^ 13 = S.L2 * S.L2 ^ 12 := by ring
    have h12 : (10 : ℝ) ^ 100 ≤ S.L2 ^ 12 := by
      have : S.L2 ≤ S.L2 ^ 12 := pow_ge_self S.L2 (by linarith) 12 (by norm_num)
      linarith
    rw [e4]
    have : (108 + 432 * S.L1 ^ 2) * (32 * S.L2) ≤ 1 * (S.L2 * S.L2 ^ 12) := by
      have h1' : (108 + 432 * S.L1 ^ 2) ≤ 540 * S.L1 ^ 2 := by nlinarith
      have h2' : 540 * S.L1 ^ 2 * 32 ≤ S.L2 ^ 12 := by
        have : S.L1 ^ 2 ≤ S.L2 := S.L1_sq_le_L2
        have h13 : S.L2 ≤ S.L2 ^ 11 := pow_ge_self S.L2 (by linarith) 11 (by norm_num)
        have h14 : S.L2 ^ 12 = S.L2 * S.L2 ^ 11 := by ring
        nlinarith
      nlinarith
    exact this
  have h1' : ε ≤ 1 / (100 * S.L2) := hε1
  have e5 : 1 / (100 * S.L2) = (1 / S.L2) / 100 := by field_simp
  have e6 : 1 / (32 * S.L2) = (1 / S.L2) / 32 := by field_simp
  have e7 : 1 / (8 * S.L2) = (1 / S.L2) / 8 := by field_simp
  have hq : 0 < 1 / S.L2 := by positivity
  rw [e5] at h1'
  rw [e6] at t2 t3
  rw [e7]
  linarith

end Comp


section CompData

variable {S : DirApproxSchedData} {h : ℝ} (G : DirKLSchedCal S) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
  (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior] (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
include G hlo hhi

/-- **The exact-score comparison data `DirKLExactCompMult` for every schedule**, from the per-history facts: the exponential moment `(1/32, 16 d₁)` at the starting point, the covariance and mean
displacement bounds `B_x ∈ [𝔏₂⁻³, κ L_h/8000]`, the forward KL bound `ε ≤ 1/(100 𝔏₂)`, the auxiliary point targets and their distances `r` (`r² ≤ d₁`) from the Euler look-ahead point.  The exact
auxiliary points are the canonical ones `dirKLExactAux`; `δ_a = Da S h = (6 + 10 C_* e^{c_ρ} J²) h ε_n`, `(c, K, R) = (1/2880, 6545 d₁, RG)`, `c₀' = 1/(8 𝔏₂)`. -/
def exactCompSched (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    {Bx ε r : ℝ} (hBx0 : 1 / S.L2 ^ 3 ≤ Bx) (hBx1 : Bx ≤ S.X.κ * S.tol h / 8000) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / (100 * S.L2)) (hr : r ^ 2 ≤ S.d1)
    (hmS : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1))
    (hstartX : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ Bx)
    (hlookX : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
      (Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))) ≤ Bx)
    (hKLX : Tests.approxKLForward prior s h q.1 (Channel.posteriorMean prior s q.1) ≤ ε)
    (hauxX : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s q.1)
        (dirKLExactAux S prior s h q.1 kk pp) ≤ Bx)
    (hauxD : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      ‖dirKLExactAux S prior s h q.1 kk pp -
        Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))‖ ≤ r) :
    DirKLExactCompMult prior (schedParams S h) (schedParams_two_le_J S h) s h score (klSched S h) (S.Ec h)
      (1 / (8 * S.L2)) q where
  Bx := Bx
  ε := ε
  r := r
  δa := Da S h
  c := 1 / 2880
  K := KG S
  R := RG S
  xe := fun kk pp => dirKLExactAux S prior s h q.1 kk pp
  hBx := lt_of_lt_of_le (by have := S.L2_pos; positivity) hBx0
  hmS := hmS
  hstartX := hstartX
  hlookX := hlookX
  hKLX := hKLX
  hauxX := hauxX
  hauxD := hauxD
  hc := by
    show (1 / 2880 : ℝ) ≤ Posterior.forwardMomentsExp (1 / 32)
    rw [fme32]; norm_num
  hK := by
    show Posterior.forwardMomentsConst (1 / 32) * (16 * S.d1 + r ^ 2) ≤ KG S
    rw [fmc32]; unfold KG; nlinarith
  hnumE := hnumE_sched G hlo hhi
  hnumA := compShift_Da G hlo hhi
  hs1 := hs1_sched G hlo hhi
  mS := mS_sched G hlo hhi Bx (lt_of_lt_of_le (by have := S.L2_pos; positivity) hBx0) hBx1
  mE := mE_sched G hlo hhi Bx ε hBx0 hBx1 hε0 (by
    have : 1 / (100 * S.L2) ≤ 1 := by
      have := L2_huge S
      rw [div_le_one (by positivity)]; nlinarith
    linarith)
  mA := mA_sched G hlo hhi Bx (lt_of_lt_of_le (by have := S.L2_pos; positivity) hBx0) hBx1
  mK := mK_sched G hlo hhi Bx ε (lt_of_lt_of_le (by have := S.L2_pos; positivity) hBx0) hBx1 hε1

end CompData

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
