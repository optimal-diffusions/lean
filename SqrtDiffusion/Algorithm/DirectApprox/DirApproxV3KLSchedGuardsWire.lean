import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsInputs

/-! # Scalar guards of the v3 KL assembly for a general schedule: the chain, the displacement hypotheses and the margins of the wired bound of `Goodᶜ ∩ Acc`

`docs/implementation/T5-v3-sched-guards.md`.  For every `S : DirApproxSchedData` (with `DirKLSchedCal S`), every `h_f ≤ h ≤ h_c` and every `ϑ ∈ [10⁻⁶, 1/32]`, with the side family
`kSide S ϑ`, the node constants `knSched S h (ϑ/90)` and the forward KL stage `klSched S h`:

* `chain_sched : DirKLChain`, `disp_sched : DirKLDispHyp` (with `R' = RsSched`), `num_sched : DirKLGoodNum` (needs `ϑ ≤ 1/330`, `d₁ ≥ 10⁵⁴`);
* `hδnode_sched`, `hδaux_sched` (the smallness of the displacements), `hmarginRet_sched` (`L₁ d_Δ² / a_h ≪ 1` and `a_h L₁ R_β² ≪ 1`: the margin of `lem:gaussian-query`, for every `L, c` with
  `c/L ≥ 1/𝔏₁`), `hCdom_sched` (for every `c/L ≤ 1` and `C_d ≥ C_{cand} e²`);
* `hKJ`, `hh6`, `hcfpos`, `hEc0`.

General-schedule versions of `chainW`, `dispW`, `numSmall`, `hδnodeW`, `hδauxW`, `hmarginSm`, `hCdom_cls` of `DirApproxV3KLDomWireClsWitness`: the equalities at `h = h_c` used there
(`a = c_a/(d₂ 𝔏₂⁷)`, `(hε)² = c_a/(d₁ 𝔏₂¹⁴)`, `C_* = 32`, `c_ρ = 1`, `K_est = 1`) are replaced by `(hε_n)² ≤ 𝔏₁² a_h/𝔏₂⁶` (exact: `(hE_h)² = a_h/𝔏₂⁶`), `C_* ≤ 𝔏₁`, `c_ρ ≤ 1`, `K_est ≤ 𝔏₁`. -/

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
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)

/-- The coefficient `6 + 10 C_* e^{c_ρ} J²` of the displacement of an auxiliary point. -/
def Dcoef (S : DirApproxSchedData) : ℝ := 6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2

theorem Dcoef_le (S : DirApproxSchedData) : Dcoef S ≤ 130 * S.L1 ^ 5 := by
  have hC := Cs_le S
  have hC0 : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
  have he : Real.exp S.A.cRho ≤ 3 := by
    have h1 : Real.exp S.A.cRho ≤ Real.exp 1 := Real.exp_le_exp.mpr S.A.cRho_le_one
    have := Real.exp_one_lt_d9
    linarith
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 : (S.J : ℝ) ^ 2 ≤ (2 * S.L1 ^ 2) ^ 2 := pow_le_pow_left₀ hJ0 (J_le2 S) 2
  have hL := S.L1_ge
  have hL5 : (1 : ℝ) ≤ S.L1 ^ 5 := one_le_pow₀ (by linarith)
  unfold Dcoef
  have h1 : 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2 ≤ 10 * S.L1 * 3 * (2 * S.L1 ^ 2) ^ 2 := by
    have := Real.exp_pos S.A.cRho
    calc 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2
        ≤ 10 * S.L1 * 3 * (S.J : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : S.X.Cstar * Real.exp S.A.cRho ≤ S.L1 * 3 := mul_le_mul hC he this.le (by linarith)
          nlinarith
      _ ≤ 10 * S.L1 * 3 * (2 * S.L1 ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hJ2 (by positivity)
  have e : 10 * S.L1 * 3 * (2 * S.L1 ^ 2) ^ 2 = 120 * S.L1 ^ 5 := by ring
  nlinarith

theorem Dcoef_le_L2 (S : DirApproxSchedData) : Dcoef S ≤ 130 * S.L2 := by
  have h1 := Dcoef_le S
  have h2 : S.L1 ^ 5 ≤ S.L2 := by
    have := L1_pow6_le S
    have hL : 1 ≤ S.L1 := by linarith [S.L1_ge]
    have : S.L1 ^ 5 ≤ S.L1 ^ 6 := pow_le_pow_right₀ hL (by norm_num)
    linarith [L1_pow6_le S]
  linarith

theorem Dcoef_nonneg (S : DirApproxSchedData) : 0 ≤ Dcoef S := by
  unfold Dcoef
  have := S.X.Cstar_ge
  positivity

theorem one_le_Dcoef (S : DirApproxSchedData) : 6 ≤ Dcoef S := by
  unfold Dcoef
  have := S.X.Cstar_ge
  have : 0 ≤ 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2 := by positivity
  linarith

section Wire

variable {S : DirApproxSchedData} {h : ℝ} (G : DirKLSchedCal S) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include G hlo hhi

/-- `d_Δ`-smallness: `Dcoef · (h ε_n) ≤ 1/𝔏₂⁴`. -/
theorem Da_small : Dcoef S * (h * S.epsN h) ≤ 1 / S.L2 ^ 4 := by
  have h1 := Dcoef_le_L2 S
  have hU := U_le hlo hhi
  have hU0 := U_nonneg hlo hhi
  have hL := S.L2_pos
  have hL1 : 1 ≤ S.L2 := by linarith [L2_huge S]
  calc Dcoef S * (h * S.epsN h) ≤ (130 * S.L2) * (1 / S.L2 ^ 6) :=
        mul_le_mul h1 hU hU0 (by positivity)
    _ = 130 / S.L2 ^ 5 := by field_simp
    _ ≤ 1 / S.L2 ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (130 : ℝ) ≤ S.L2 := by linarith [L2_huge S]
        nlinarith [pow_pos hL 4]

/-- The margin of `lem:gaussian-query` from `d_Δ ≤ 130 𝔏₂ (h ε_n)` and `R_β² ≤ 3·10⁶ d₁`. -/
theorem margin_core {dΔ Rβ : ℝ} (hd0 : 0 ≤ dΔ) (hd : dΔ ≤ 130 * S.L2 * (h * S.epsN h))
    (hR0 : 0 ≤ Rβ) (hR : Rβ ^ 2 ≤ 3e6 * S.d1) :
    (dΔ / Real.sqrt (S.prec h) + Real.sqrt (S.prec h) * Rβ) ^ 2 ≤ 1 / S.L1 := by
  have ha := S.prec_pos h
  have hL1 := S.L1_pos
  have hL2 := S.L2_pos
  have hL2h := L2_huge S
  have hd1 := S.d1_pos
  have hF1 := aL1d2_le hlo hhi
  have hUa := U_sq_a hlo hhi
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  have hxx : 0 ≤ 130 * S.L2 * (h * S.epsN h) := by
    have := U_nonneg hlo hhi; positivity
  have hdd : dΔ ^ 2 ≤ (130 * S.L2 * (h * S.epsN h)) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have e1 : (130 * S.L2 * (h * S.epsN h)) ^ 2 = 16900 * S.L2 ^ 2 * (h * S.epsN h) ^ 2 := by ring
  rw [e1] at hdd
  refine dirKL_margin_of_parts (a := S.prec h) (L := S.L1) (c := 1) ha hL1 ?_ ?_
  · -- L1 dΔ² ≤ a/4
    have h1 : 16900 * S.L2 ^ 2 * (h * S.epsN h) ^ 2 ≤ 16900 * S.L2 ^ 2 * (S.L1 ^ 2 * S.prec h / S.L2 ^ 6) :=
      mul_le_mul_of_nonneg_left hUa (by positivity)
    have h2 : 16900 * S.L2 ^ 2 * (S.L1 ^ 2 * S.prec h / S.L2 ^ 6) = 16900 * S.L1 ^ 2 * S.prec h / S.L2 ^ 4 := by
      field_simp
    have h4 : S.L1 ^ 32 ≤ S.L2 ^ 4 := by
      calc S.L1 ^ 32 = (S.L1 ^ 8) ^ 4 := by ring
        _ ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by positivity) S.L1_pow_eight_le_L2 4
    have hx := S.L1_ge
    have h29 : (104 : ℝ) ^ 29 ≤ S.L1 ^ 29 := pow_le_pow_left₀ (by norm_num) hx 29
    have h3 : S.L1 * (16900 * S.L1 ^ 2 * S.prec h / S.L2 ^ 4) ≤ S.prec h * (1 / 4) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h5 : (4 : ℝ) * 16900 * S.L1 ^ 3 ≤ S.L2 ^ 4 := by
        have : S.L1 ^ 32 = S.L1 ^ 3 * S.L1 ^ 29 := by ring
        have h6 : (0 : ℝ) ≤ S.L1 ^ 3 := by positivity
        have : (4 : ℝ) * 16900 ≤ 104 ^ 29 := by norm_num
        nlinarith
      nlinarith [mul_pos ha hL1]
    calc S.L1 * dΔ ^ 2 ≤ S.L1 * (16900 * S.L2 ^ 2 * (S.L1 ^ 2 * S.prec h / S.L2 ^ 6)) :=
          mul_le_mul_of_nonneg_left (hdd.trans h1) hL1.le
      _ = S.L1 * (16900 * S.L1 ^ 2 * S.prec h / S.L2 ^ 4) := by rw [h2]
      _ ≤ S.prec h * (1 / 4) := h3
  · -- L1 a Rβ² ≤ 1/4
    have h1 : S.L1 * S.prec h * Rβ ^ 2 ≤ S.L1 * S.prec h * (3e6 * S.d1) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    have h2 : S.L1 * S.prec h * (3e6 * S.d1) = 3e6 * (S.prec h * S.L1 * S.d2) / S.L2 := by
      rw [hd2]; field_simp
    have h3 : 3e6 * (S.prec h * S.L1 * S.d2) / S.L2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hL2]
      nlinarith
    linarith

theorem Rbeta_sq {e3 : ℝ} (he3 : 0 ≤ e3) (he3' : e3 ≤ 2) :
    (e3 * S.Ec h + 385 * Real.sqrt (17 * S.d1)) ^ 2 ≤ 3e6 * S.d1 := by
  have hd1 := S.d1_pos
  have hE0 := S.Ec_nonneg h
  have hE : S.Ec h ^ 2 ≤ S.d1 := Ec_sq_le_d1 hlo hhi
  have hs : Real.sqrt (17 * S.d1) ^ 2 = 17 * S.d1 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (17 * S.d1)
  have hEs : S.Ec h ≤ Real.sqrt S.d1 := by
    rw [show S.Ec h = Real.sqrt (S.Ec h ^ 2) from (Real.sqrt_sq hE0).symm]
    exact Real.sqrt_le_sqrt hE
  have hq : Real.sqrt (17 * S.d1) = Real.sqrt 17 * Real.sqrt S.d1 := Real.sqrt_mul (by norm_num) _
  have h17 : Real.sqrt 17 ≤ 4.2 := by
    rw [show (4.2:ℝ) = Real.sqrt (4.2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsd : Real.sqrt S.d1 ^ 2 = S.d1 := Real.sq_sqrt hd1.le
  have hsd0 := Real.sqrt_nonneg S.d1
  have : e3 * S.Ec h + 385 * Real.sqrt (17 * S.d1) ≤ 1700 * Real.sqrt S.d1 := by
    rw [hq]
    have h1 : e3 * S.Ec h ≤ 2 * Real.sqrt S.d1 := mul_le_mul he3' hEs hE0 (by norm_num)
    have h2 : 385 * (Real.sqrt 17 * Real.sqrt S.d1) ≤ 385 * (4.2 * Real.sqrt S.d1) := by gcongr
    nlinarith
  have h0 : 0 ≤ e3 * S.Ec h + 385 * Real.sqrt (17 * S.d1) := by positivity
  calc (e3 * S.Ec h + 385 * Real.sqrt (17 * S.d1)) ^ 2 ≤ (1700 * Real.sqrt S.d1) ^ 2 := pow_le_pow_left₀ h0 this 2
    _ = 1700 ^ 2 * S.d1 := by rw [mul_pow, hsd]
    _ ≤ 3e6 * S.d1 := by nlinarith

theorem exp3h_bounds : 1 ≤ Real.exp (3 * h) ∧ Real.exp (3 * h) ≤ 2 := by
  have hh := h_pos hlo hhi
  obtain ⟨h1, h2, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  exact ⟨h1, h2⟩

theorem euler_d_le : (Real.exp (3 * h) - 1) * S.Ec h ≤ 130 * S.L2 * (h * S.epsN h) := by
  have hh := h_pos hlo hhi
  obtain ⟨-, -, h6, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh.le (S.three_h_le_log_two hlo hhi)
  have hE := Ec_le_epsN' hlo hhi G
  have hE0 := S.Ec_nonneg h
  have hU0 := U_nonneg hlo hhi
  have hL := S.L2_pos
  have hL1 : 1 ≤ S.L2 := by linarith [L2_huge S]
  have h1 : (Real.exp (3 * h) - 1) * S.Ec h ≤ (6 * h) * S.epsN h :=
    mul_le_mul h6 hE hE0 (by positivity)
  calc (Real.exp (3 * h) - 1) * S.Ec h ≤ (6 * h) * S.epsN h := h1
    _ = 6 * (h * S.epsN h) := by ring
    _ ≤ 130 * S.L2 * (h * S.epsN h) := by nlinarith

theorem node_d_le : 56 / 3 * h * S.epsN h ≤ 130 * S.L2 * (h * S.epsN h) := by
  have hU0 := U_nonneg hlo hhi
  have hL1 : 1 ≤ S.L2 := by linarith [L2_huge S]
  have e : 56 / 3 * h * S.epsN h = 56 / 3 * (h * S.epsN h) := by ring
  rw [e]; nlinarith

theorem aux_d_le : Dcoef S * h * S.epsN h ≤ 130 * S.L2 * (h * S.epsN h) := by
  have hU0 := U_nonneg hlo hhi
  have h1 := Dcoef_le_L2 S
  have e : Dcoef S * h * S.epsN h = Dcoef S * (h * S.epsN h) := by ring
  rw [e]; exact mul_le_mul_of_nonneg_right h1 hU0

theorem trace_small {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) :
    (schedParams S h).a * (16 * S.d1 / (kSide S ϑ).cf) ≤ 1 ∧
    (schedParams S h).a * ((kSide S ϑ).Ks / (kSide S ϑ).cs) ≤ 1 := by
  have hap := S.prec_pos h
  have hd1 := S.d1_pos
  have hL2h := L2_huge S
  have had := prec_d1_small hlo hhi
  have hL := S.L2_pos
  have h6 : S.L2 ^ 6 ≥ 10 ^ 100 := by
    have : S.L2 ≤ S.L2 ^ 6 := pow_ge_self S.L2 (by linarith) 6 (by norm_num)
    linarith
  have hsmall : S.prec h * S.d1 ≤ 1 / 10 ^ 100 := had.trans (one_div_le_one_div_of_le (by norm_num) h6)
  have hϑ0 : 0 < ϑ := lt_of_lt_of_le (by norm_num) h0
  constructor
  · show S.prec h * (16 * S.d1 / ϑ) ≤ 1
    have e : S.prec h * (16 * S.d1 / ϑ) = 16 * (S.prec h * S.d1) / ϑ := by field_simp
    rw [e, div_le_one hϑ0]
    nlinarith
  · show S.prec h * (16 * S.d1 / (1 / 32)) ≤ 1
    have : 16 * S.d1 / (1 / 32 : ℝ) = 512 * S.d1 := by field_simp; norm_num
    rw [this]; nlinarith

/-- **The retained-point margin of `lem:gaussian-query`** for every `L, c` with `c/L ≥ 1/𝔏₁`:
`(d_Δ/√a + √a R_β)² ≤ c/L` at every non-cache evaluation. -/
theorem hmarginRet_sched {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) {L c : ℝ} (hLc : 1 / S.L1 ≤ c / L)
    (e : DirApproxV3KLEval (schedParams S h)) (he : e.1 ≠ .cache) :
    ((dirKLRetConsts (schedParams S h) h (kSide S ϑ) (S.Ec h) S.d1
        (dirKLDlate (schedParams S h) h (NN S) S.A.cRho (S.epsN h)) e).1 / Real.sqrt (schedParams S h).a +
      Real.sqrt (schedParams S h).a *
        (dirKLRetConsts (schedParams S h) h (kSide S ϑ) (S.Ec h) S.d1
          (dirKLDlate (schedParams S h) h (NN S) S.A.cRho (S.epsN h)) e).2.1) ^ 2 ≤ c / L := by
  refine le_trans ?_ hLc
  have hE0 := S.Ec_nonneg h
  have hRb := Rbeta_sq G hlo hhi (e3 := Real.exp (3 * h)) (Real.exp_pos _).le (exp3h_bounds G hlo hhi).2
  have hRb0 : 0 ≤ Real.exp (3 * h) * S.Ec h + 385 * Real.sqrt (17 * S.d1) := by positivity
  have hNJ : ((NN S + 1 : ℕ) : ℝ) = (S.J : ℝ) := by rw [← hNJ S]
  have hU0 := U_nonneg hlo hhi
  obtain ⟨σ, i⟩ := e
  have ha : (schedParams S h).a = S.prec h := rfl
  cases σ with
  | cache => exact absurd rfl he
  | startCov =>
    simp only [dirKLRetConsts, ha]
    have hap := S.prec_pos h
    have hd2 := S.d2_pos
    have hF1 := aL1d2_le hlo hhi
    have hR : (kSide S ϑ).R = Real.sqrt S.d2 := rfl
    rw [hR]
    have hs : Real.sqrt (S.prec h) * Real.sqrt S.d2 = Real.sqrt (S.prec h * S.d2) := (Real.sqrt_mul hap.le _).symm
    rw [zero_div, zero_add, hs, Real.sq_sqrt (by positivity)]
    rw [le_div_iff₀ S.L1_pos]
    nlinarith
  | eulerCov l =>
    simp only [dirKLRetConsts, ha]
    exact margin_core G hlo hhi (mul_nonneg (by have := (exp3h_bounds G hlo hhi).1; linarith) hE0)
      (euler_d_le G hlo hhi) hRb0 hRb
  | node kk i' j =>
    simp only [dirKLRetConsts, dirKLDlate, ha]
    exact margin_core G hlo hhi (by have := h_pos hlo hhi; have := S.epsN_nonneg h; positivity)
      (node_d_le G hlo hhi) hRb0 hRb
  | auxCov kk p =>
    simp only [dirKLRetConsts, dirKLDlate, ha]
    have hC : (schedParams S h).Cstar = S.X.Cstar := rfl
    rw [hNJ, hC]
    have hDa : (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * h * S.epsN h ≤ 130 * S.L2 * (h * S.epsN h) :=
      aux_d_le G hlo hhi
    exact margin_core G hlo hhi (by have := h_pos hlo hhi; have := S.epsN_nonneg h; have := S.X.Cstar_ge; positivity)
      hDa hRb0 hRb
  | validation i' j =>
    simp only [dirKLRetConsts, dirKLDlate, ha]
    exact margin_core G hlo hhi (by have := h_pos hlo hhi; have := S.epsN_nonneg h; positivity)
      (node_d_le G hlo hhi) hRb0 hRb

theorem hexp_sched {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (hLc : c / L ≤ 1)
    (e : DirApproxV3KLEval (schedParams S h)) (he : e.1 ≠ .cache) :
    Real.exp (1 + c / (2 * L) +
      (dirKLRetConsts (schedParams S h) h (kSide S ϑ) (S.Ec h) S.d1
        (dirKLDlate (schedParams S h) h (NN S) S.A.cRho (S.epsN h)) e).2.2 / 2) ≤ Real.exp 2 := by
  obtain ⟨σ, i⟩ := e
  obtain ⟨h1, h2⟩ := trace_small G hlo hhi h0
  have hh : c / (2 * L) ≤ 1 / 2 := by
    have : c / (2 * L) = (c / L) / 2 := by field_simp
    rw [this]; linarith
  cases σ with
  | cache => exact absurd rfl he
  | startCov => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)
  | eulerCov l => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)
  | node kk i' j => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)
  | auxCov kk p => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)
  | validation i' j => simp only [dirKLRetConsts]; exact Real.exp_le_exp.mpr (by linarith)

end Wire

/-- `ϑ ≤ 1/330` is admissible: `d₁ ≥ 10⁵⁴`, so `(1/131)·16 d₁/(40 d₁ + 1218) > 1/330`. -/
theorem hcf_sched (S : DirApproxSchedData) {ϑ : ℝ} (h1 : ϑ ≤ 1 / 330) :
    ϑ ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1) := by
  have hd := d1_huge S
  refine h1.trans ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith


section CdomChain

variable {S : DirApproxSchedData} {h : ℝ} (G : DirKLSchedCal S) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include G hlo hhi

theorem C0_le_cand (e : DirApproxV3KLEval (schedParams S h)) :
    dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e ≤
      dirKLCandConst S := by
  have h1 := exp_one_le_dirKLCandConst S
  have h2 := exp_three_halves_le_dirKLCandConst S
  have h0 : 1 ≤ dirKLCandConst S := le_trans (Real.one_le_exp (by norm_num)) h1
  obtain ⟨σ, i⟩ := e
  cases σ <;> simp [dirKLC0, h0, h1, h2]

/-- **The domination constant** `C_d = C_{cand} e²` serves every `L, c` with `0 < c/L ≤ 1`. -/
theorem hCdom_sched {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (hLc : c / L ≤ 1)
    {Cd : ℝ} (hCd : dirKLCandConst S * Real.exp 2 ≤ Cd)
    (e : DirApproxV3KLEval (schedParams S h)) (he : e.1 ≠ .cache) :
    dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e *
      Real.exp (1 + c / (2 * L) +
      (dirKLRetConsts (schedParams S h) h (kSide S ϑ) (S.Ec h) S.d1
        (dirKLDlate (schedParams S h) h (NN S) S.A.cRho (S.epsN h)) e).2.2 / 2) ≤ Cd :=
  le_trans (mul_le_mul (C0_le_cand G hlo hhi e) (hexp_sched G hlo hhi h0 hL hc hLc e he) (Real.exp_pos _).le
    (le_trans (by norm_num) (le_trans (Real.one_le_exp (by norm_num)) (exp_one_le_dirKLCandConst S)))) hCd

theorem hKJ_sched : (schedParams S h).K ≤ (schedParams S h).J := le_rfl

theorem hh6_sched : h ≤ 1 / 6 := by
  have := h_small hlo hhi
  have := h_pos hlo hhi
  linarith

/-! ### The chain, the displacement hypotheses and `DirKLGoodNum` -/

variable {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32)
include h0 h1

theorem chain_sched :
    DirKLChain (N := NN S) ϑ S.L2 S.d1 h S.A.cRho (schedParams S h) (kSide S ϑ) (knSched S h (ϑ / 90)) (S.Ec h)
      (S.epsN h) (klSched S h) := by
  have hϑlo : SqrtDiffusion.RhoJ.ExpG.thetaLo ≤ ϑ :=
    (by unfold SqrtDiffusion.RhoJ.ExpG.thetaLo; norm_num : SqrtDiffusion.RhoJ.ExpG.thetaLo ≤ 1 / 10 ^ 6).trans h0
  have p0 : Parameters.CoarseTrajectoryScale (NN S + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := hNJ S ▸ S.scale hlo hhi
  have p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (NN S + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar :=
    SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale.mk' p0 hϑlo h1
  obtain ⟨hEc, hδ, hrate⟩ := S.margins hlo hhi
  rw [hNJ S] at hδ hrate
  have hρ : (schedParams S h).ρ = rhoJ S.A.cRho (NN S + 1) := by
    show Predictor.rhoJ S.A.cRho S.J = _
    rw [hNJ S]
  have hrate' : (klSched S h).k0 (schedParams S h) h + 6 * dirApproxShiftRadius (NN S + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h)
      (S.epsN h) * Real.sqrt (11 * (S.X.κ * S.tol h)) +
      2 * dirApproxShiftRadius (NN S + 1) S.L2 h (S.tol h) S.X.Cstar S.cρ (S.Ec h) (S.epsN h) * S.Ec h ≤ 4 / S.L2 := by
    have := hk0_sched hlo hhi
    linarith
  exact
    { hPJ := hNJ S
      p := p
      hC := S.X.Cstar_ge
      hc0 := S.A.cRho_pos.le
      hc1 := hcρJ_sched S
      hρ := hρ
      hκ := S.X.κ_le
      hstart_exp := ⟨h1, le_rfl⟩
      hexp_chain := ⟨le_rfl, le_rfl⟩
      hκn := by have := S.X.κp_gt; show 0 ≤ S.X.κp; linarith
      hcn0 := cn_pos h0
      hcn := le_rfl
      hEc := hEc
      hδ := hδ
      hrate := hrate'
      hεn := S.epsN_nonneg h
      hKn := hKn_sched S h (by linarith [show (0:ℝ) ≤ 1 / 10 ^ 6 by norm_num]) h1
      hεnB := hεnB_sched G hlo hhi _ rfl rfl rfl rfl (cn_ge h0) }

theorem disp_sched :
    DirKLDispHyp (N := NN S) ϑ S.L2 S.d1 h (schedParams S h) (knSched S h (ϑ / 90)) (S.Ec h) (S.epsN h)
      (RsSched S h (ϑ / 90)) := by
  have hϑlo : SqrtDiffusion.RhoJ.ExpG.thetaLo ≤ ϑ :=
    (by unfold SqrtDiffusion.RhoJ.ExpG.thetaLo; norm_num : SqrtDiffusion.RhoJ.ExpG.thetaLo ≤ 1 / 10 ^ 6).trans h0
  have hh := h_pos hlo hhi
  obtain ⟨ht, hΔ, -⟩ := S.startup_margins_exp (lt_of_lt_of_le SqrtDiffusion.RhoJ.ExpG.thetaLo_pos hϑlo) h1
    (sched_hcalExp S h0 h1) hh hhi
  rw [hNJ S] at ht hΔ
  exact
    { hEcn := Ec_le_epsN' hlo hhi G
      hh2 := hh2_sched hlo hhi
      hd1 := S.sched.common.one_lt_d1.le
      ht := ht
      hΔ := hΔ
      hK1 := Knode_ge_one S h
      hR := Real.sqrt_nonneg _
      hKR := hKR_sched S h (cn_ge h0) (cn_le h1)
      hradius := hrad_sched S h (cn_ge h0) (cn_le h1)
      hD := hD_sched G hlo hhi (cn_ge h0) (cn_le h1)
      hDq := hDq_sched G hlo hhi (cn_ge h0)
      hκL := hκL_sched hlo hhi }

theorem dataBound_nonneg_sched :
    0 ≤ dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) :=
  dirKLGood_dataBound_nonneg (chain_sched G hlo hhi h0 h1) (S.Ec_nonneg h)

/-- `(e^{3h} - 1) E_c + 2 C_* e^{c_ρ} J² h B ≤ 1/4`. -/
theorem hδ_parts_sched :
    (Real.exp (3 * h) - 1) * S.Ec h +
        2 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((NN S + 1 : ℕ) : ℝ) ^ 2 * h *
          dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) ≤ 1 / 4 := by
  have C := chain_sched G hlo hhi h0 h1
  have h1' := C.hδ
  have h2 := dirKLGood_delta_le_quarter C.p
  linarith

theorem num_sched (hcf : ϑ ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1)) :
    DirKLGoodNum h S.d1 (S.Ec h) (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) where
  hd1 := S.sched.common.one_lt_d1.le
  hh := (h_pos hlo hhi).le
  h3 := (dirKLGood_small_step S hlo hhi).1
  h3e := (dirKLGood_small_step S hlo hhi).2
  hsmall := by
    have hB0 := dataBound_nonneg_sched G hlo hhi h0 h1
    have hδ := hδ_parts_sched G hlo hhi h0 h1
    have hC := (chain_sched G hlo hhi h0 h1).hC
    have hr : 0 ≤ 2 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((NN S + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) := by
      have : 0 ≤ (schedParams S h).Cstar := by linarith
      have := h_pos hlo hhi
      positivity
    linarith
  hstart32 := ⟨le_rfl, le_rfl⟩
  hcf := hcf
  hKf := le_rfl
  hRs := dirKLGood_anchor_radius S hhi (half_le_self (Real.sqrt_nonneg _))
  hRn := dirKLGood_anchor_radius S hhi ((half_le_self (Real.sqrt_nonneg _)).trans (RnSched_ge_sqrt_d2 S h (cn_pos h0)))
  hRv := dirKLGood_anchor_radius S hhi ((half_le_self (Real.sqrt_nonneg _)).trans (RnSched_ge_sqrt_d2 S h (cn_pos h0)))

theorem hδnode_sched :
    56 / 3 * h * S.epsN h + 4 * dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) * h +
      (Real.exp (3 * h) - 1) * S.Ec h ≤ 1 := by
  have C := chain_sched G hlo hhi h0 h1
  have hB := dataBound_nonneg_sched G hlo hhi h0 h1
  have hδ := hδ_parts_sched G hlo hhi h0 h1
  have h6 := node_d_le G hlo hhi
  have hU := Da_small G hlo hhi
  have hh := h_pos hlo hhi
  have hC : 32 ≤ (schedParams S h).Cstar := C.hC
  have hcr : 0 ≤ S.A.cRho := C.hc0
  have he1 : 1 ≤ Real.exp S.A.cRho := Real.one_le_exp hcr
  have hN0 : (1 : ℝ) ≤ ((NN S + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hN1 : (1 : ℝ) ≤ ((NN S + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hN0
  have hBh : 0 ≤ dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) * h := by positivity
  have h4 : 4 * dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) * h ≤
      2 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((NN S + 1 : ℕ) : ℝ) ^ 2 * h *
          dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) := by
    have hk : 4 ≤ 2 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((NN S + 1 : ℕ) : ℝ) ^ 2 := by
      have : 2 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((NN S + 1 : ℕ) : ℝ) ^ 2 ≥ 2 * 32 * 1 * 1 := by gcongr
      linarith
    nlinarith
  have hE0 : 0 ≤ (Real.exp (3 * h) - 1) * S.Ec h := by
    have := (exp3h_bounds G hlo hhi).1; have := S.Ec_nonneg h; nlinarith
  have hsm : 56 / 3 * h * S.epsN h ≤ 1 / 2 := by
    have h1' : 56 / 3 * h * S.epsN h ≤ 130 * S.L2 * (h * S.epsN h) := h6
    have h2' : 130 * S.L2 * (h * S.epsN h) ≤ 130 * S.L2 * (1 / S.L2 ^ 6) :=
      mul_le_mul_of_nonneg_left (U_le hlo hhi) (by have := S.L2_pos; positivity)
    have hL := S.L2_pos
    have h3' : 130 * S.L2 * (1 / S.L2 ^ 6) = 130 / S.L2 ^ 5 := by field_simp
    have h5 : 130 / S.L2 ^ 5 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : S.L2 ≤ S.L2 ^ 5 := pow_ge_self S.L2 (by linarith [L2_huge S]) 5 (by norm_num)
      nlinarith [L2_huge S]
    linarith
  linarith

theorem hδaux_sched :
    (6 + 10 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((NN S + 1 : ℕ) : ℝ) ^ 2) * h * S.epsN h +
      2 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((NN S + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) + (Real.exp (3 * h) - 1) * S.Ec h ≤ 1 := by
  have h1' := hδ_parts_sched G hlo hhi h0 h1
  have hNJ' : ((NN S + 1 : ℕ) : ℝ) = (S.J : ℝ) := by rw [← hNJ S]
  have hC : (schedParams S h).Cstar = S.X.Cstar := rfl
  have h2 := Da_small G hlo hhi
  rw [hNJ', hC] at h1' ⊢
  have e : (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * h * S.epsN h =
      Dcoef S * (h * S.epsN h) := by unfold Dcoef; ring
  rw [e]
  have hL : (1 : ℝ) / S.L2 ^ 4 ≤ 1 / 2 := by
    have := S.L2_pos
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : S.L2 ≤ S.L2 ^ 4 := pow_ge_self S.L2 (by linarith [L2_huge S]) 4 (by norm_num)
    nlinarith [L2_huge S]
  linarith

end CdomChain

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
