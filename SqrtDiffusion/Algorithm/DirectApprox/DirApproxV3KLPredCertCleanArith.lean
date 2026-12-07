import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertII

/-!
# `prop:predictor-certificate` (ii): the explicit bounds in the manuscript's form

`docs/implementation/T5-v3-predcert-clean.md`.  Arithmetic only: the two explicit bounds of `DirApproxV3KLPredCertII`

* `dirKLPredScoreBound S h ε_sc` (the two terms `𝔏₂⁹ h̄ ε_sc²/η` and `J_cov(288 C'(1+B_δ)𝔏₂²/(c_a ϑ²)) h̄ ε_sc²/η`),
* `dirKLPredRandBound S h μ` (`(J(J+2)2 + card Eval) μ(univ) e^{-𝔏₁/2}`)

are simplified, on every coarse step size `h_f ≤ h ≤ h_c` of every admissible schedule with `DirKLSchedCal S`, to

* `dirKLPredScoreBound S h ε_sc ≤ K 𝔏₂⁹ h ε_sc²/η`, `K = dirKLPredScoreConst S` (`dirKLPredScoreBound_le_clean`; `h̄ = h` on coarse steps; `K ≤ 𝔏₂ⁿ` for an `n` depending only on `K`,
  `dirKLPredScoreConst_le_pow`);
* `dirKLPredRandBound S h μ ≤ μ(univ) · 280 C₀⁴ 𝔏₂ e^{-𝔏₁/2} ≤ μ(univ) · 280 C₀⁴ e^{-𝔏₁/4}` (`dirKLPredRandBound_le_clean`, `dirKLPredRandBound_le_exp`), using `𝔏₂ ≤ e^{𝔏₁/4}` (`L2_le_exp_quarter`, from
  `64 C_{𝔏₂}² ≤ C_{𝔏₁} ≤ 𝔏₁` in `DirApproxExtra`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

/-- **The coefficient of `dirKLPredScoreBound` in the manuscript's form**: `K = 256 C₀⁴ C_dom/(c_cov² c_a) + 1152 e³ C₀/(c_a c_rep²)`, with `C_dom = C_cand e²`
(`dirKLCandConst S = exp(1 + 624 · interpRemainder(2)(C₀ + 1)⁴)`).  An absolute constant: it depends only on `C₀`, `c_a`, `c_cov`, `c_rep` (`dirKLRepConst`). -/
def dirKLPredScoreConst (S : DirApproxSchedData) : ℝ :=
  256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca) + 1152 * Real.exp 3 * S.c.C0 / (S.c.ca * dirKLRepConst ^ 2)

theorem dirKLPredScoreConst_nonneg (S : DirApproxSchedData) : 0 ≤ dirKLPredScoreConst S := by
  have := S.c.ca_pos
  have := S.X.cCov_pos
  have := S.c.one_le_C0
  have := dirKLRepConst_pos
  unfold dirKLPredScoreConst dirKLCandConst
  positivity

section Facts

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include G hlo hhi

/-- **The margin facts of the schedule at an Euler evaluation**: the trace budget `a_h 16 𝔡₁/c_f` (with `c_f = ϑ = 1/10400`) and the displacement margin `B_δ = (b (e^{3h} - 1) E_c/√a_h)²`
of `dirKLPredScoreBound` are at most `1`.  Both follow from `DirKLScheduleGuards.hmargin`. -/
theorem dirKLPred_margin_facts :
    S.prec h * (16 * S.d1 / dirKLPredTheta) ≤ 1 ∧
      (Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2 ≤ 1 := by
  have Gd := dirKLPred_guards G hlo hhi
  have hh0 : 0 ≤ h := (S.sched.hF_pos.trans_le hlo).le
  have hL : 0 < S.L1 := S.L1_pos
  have hL104 := S.L1_ge
  have hmarg : ((Real.exp (3 * h) - 1) * S.Ec h / Real.sqrt (S.prec h) +
      Real.sqrt (S.prec h) * (Real.exp (3 * h) * S.Ec h + 385 * Real.sqrt (17 * S.d1))) ^ 2 ≤ 1 / S.L1 := by
    have hJ0 : 0 < S.J := S.sched.common.J_pos
    exact Gd.hmargin ⟨.eulerCov 0, ⟨0, by show 0 < 2 * S.J; omega⟩⟩ (by simp)
  have ha : 0 < S.prec h := S.prec_pos h
  have hd1 : 1 < S.d1 := S.sched.common.one_lt_d1
  have hEc := S.Ec_nonneg h
  have he3 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hsa : 0 < Real.sqrt (S.prec h) := Real.sqrt_pos.2 ha
  set x := (Real.exp (3 * h) - 1) * S.Ec h / Real.sqrt (S.prec h) with hx
  set y0 := Real.sqrt (S.prec h) * (385 * Real.sqrt (17 * S.d1)) with hy0
  have hx0 : 0 ≤ x := by
    rw [hx]; exact div_nonneg (mul_nonneg (by linarith) hEc) hsa.le
  have hy00 : 0 ≤ y0 := by rw [hy0]; positivity
  have hsum : x + y0 ≤ x + Real.sqrt (S.prec h) *
      (Real.exp (3 * h) * S.Ec h + 385 * Real.sqrt (17 * S.d1)) := by
    have : 0 ≤ Real.sqrt (S.prec h) * (Real.exp (3 * h) * S.Ec h) := by positivity
    rw [hy0]; nlinarith
  have hinv : 1 / S.L1 ≤ 1 / 104 := by
    rw [div_le_div_iff₀ hL (by norm_num)]; linarith
  have hT : (x + y0) ^ 2 ≤ 1 / 104 := by
    refine le_trans ?_ (hmarg.trans hinv)
    exact pow_le_pow_left₀ (by positivity) hsum 2
  have hx2 : x ^ 2 ≤ 1 / 104 := le_trans (by nlinarith) hT
  have hy2 : y0 ^ 2 ≤ 1 / 104 := le_trans (by nlinarith) hT
  have hy0sq : y0 ^ 2 = S.prec h * (385 ^ 2 * 17 * S.d1) := by
    rw [hy0, mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (by positivity)]
    ring
  have had : S.prec h * S.d1 ≤ 1 / (104 * (385 ^ 2 * 17)) := by
    have h1 : S.prec h * (385 ^ 2 * 17 * S.d1) ≤ 1 / 104 := hy0sq ▸ hy2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_, ?_⟩
  · have e : S.prec h * (16 * S.d1 / dirKLPredTheta) = (16 * 10400) * (S.prec h * S.d1) := by
      unfold dirKLPredTheta; field_simp
    rw [e]
    have : (16 * 10400 : ℝ) * (S.prec h * S.d1) ≤ 16 * 10400 * (1 / (104 * (385 ^ 2 * 17))) :=
      mul_le_mul_of_nonneg_left had (by norm_num)
    refine this.trans (by norm_num)
  · have hqs : Oracle.queryScale (S.prec h) ^ 2 = 1 + S.prec h := by
      unfold Oracle.queryScale; rw [Real.sq_sqrt (by linarith)]
    have ha1 : S.prec h ≤ 1 := by
      have : S.prec h ≤ S.prec h * S.d1 := by nlinarith
      refine this.trans (had.trans ?_); norm_num
    have e : (Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2 =
        (1 + S.prec h) * x ^ 2 := by
      rw [hx, ← hqs, ← mul_pow]; congr 1; ring
    rw [e]
    nlinarith

end Facts

/-- Arithmetic of the replica term: with trace budget `≤ 1`, `B_δ ∈ [0, 1]`, `J ≤ 2 C₀ 𝔏₁`, `1 ≤ 𝔏₁ ≤ 𝔏₂`, `ϑ > 0`, the coefficient is at most `1152 e³ C₀/(c_a ϑ²) · 𝔏₂⁹`. -/
theorem dirKLPred_replicaCoef_le {J C0 ca ϑ L1 L2 tr Bδ : ℝ} (hJ0 : 0 ≤ J) (hJ : J ≤ 2 * C0 * L1) (hC0 : 1 ≤ C0)
    (hca : 0 < ca) (hϑ : 0 < ϑ) (hL1 : 1 ≤ L1) (hL12 : L1 ≤ L2) (htr : tr ≤ 1) (hB0 : 0 ≤ Bδ) (hB : Bδ ≤ 1) :
    J * (288 * (Real.exp 1 * Real.exp (1 + 1 / (2 * L1) + tr / 2)) * (1 + Bδ) * (L2 ^ 2 / (ca * ϑ ^ 2))) ≤
      1152 * Real.exp 3 * C0 / (ca * ϑ ^ 2) * L2 ^ 9 := by
  have hL1p : 0 < L1 := by linarith
  have hL2p : 0 < L2 := by linarith
  have hexp : Real.exp 1 * Real.exp (1 + 1 / (2 * L1) + tr / 2) ≤ Real.exp 3 := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 1 / (2 * L1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hq : 0 ≤ L2 ^ 2 / (ca * ϑ ^ 2) := by positivity
  have hC0p : 0 < C0 := by linarith
  calc J * (288 * (Real.exp 1 * Real.exp (1 + 1 / (2 * L1) + tr / 2)) * (1 + Bδ) *
        (L2 ^ 2 / (ca * ϑ ^ 2)))
      ≤ (2 * C0 * L1) * (288 * Real.exp 3 * 2 * (L2 ^ 2 / (ca * ϑ ^ 2))) := by
        refine mul_le_mul hJ ?_ (by positivity) (by positivity)
        refine mul_le_mul ?_ le_rfl hq (by positivity)
        refine mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by linarith) (by linarith) (by positivity)
    _ = 1152 * Real.exp 3 * C0 / (ca * ϑ ^ 2) * (L1 * L2 ^ 2) := by field_simp; ring
    _ ≤ 1152 * Real.exp 3 * C0 / (ca * ϑ ^ 2) * L2 ^ 9 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h9 : L2 ^ 3 ≤ L2 ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc L1 * L2 ^ 2 ≤ L2 * L2 ^ 2 := by gcongr
          _ = L2 ^ 3 := by ring
          _ ≤ L2 ^ 9 := h9

section Score

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)

/-- On a coarse step size `h̄ = max {h, h_f} = h`. -/
theorem barH_eq_of_hF_le (hlo : S.hF ≤ h) : S.sched.barH h = h := max_eq_left hlo

include G hlo hhi

/-- **`dirKLPredScoreBound` in the manuscript's form `𝔏₂^C h ε_sc²/η`**: at every coarse step size `h_f ≤ h ≤ h_c` of every admissible schedule with `DirKLSchedCal`,
`dirKLPredScoreBound S h ε_sc ≤ K 𝔏₂⁹ h ε_sc²/η` with the absolute constant `K = dirKLPredScoreConst S`
(`= 256 C₀⁴ C_dom/(c_cov² c_a) + 1152 e³ C₀/c_a`, `C_dom = C_cand e²`).  The replica term uses `J ≤ 2 C₀ 𝔏₁`, `𝔏₁ ≤ 𝔏₂`, the trace budget `≤ 1` and `B_δ ≤ 1`
(`dirKLPred_margin_facts`); its exponent is `5 ≤ 9`. -/
theorem dirKLPredScoreBound_le_clean (εsc : ℝ) :
    dirKLPredScoreBound S h εsc ≤
      ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) := by
  obtain ⟨htr, hBd⟩ := dirKLPred_margin_facts G hlo hhi
  have hη := S.eta_pos'
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hL2 := S.L2_pos
  have hca := S.c.ca_pos
  have hcc := S.X.cCov_pos
  have hC0 := S.c.one_le_C0
  have hCd : 0 ≤ dirKLCandConst S * Real.exp 2 := by
    have := (Real.exp_pos (1 + 624 * interpolationRemainderConstant 2 * (S.c.C0 + 1) ^ 4))
    unfold dirKLCandConst; positivity
  have hX : 0 ≤ h * εsc ^ 2 / S.eta := by positivity
  have hbar := barH_eq_of_hF_le hlo
  unfold dirKLPredScoreBound
  rw [hbar]
  have hrep := dirKLPred_replicaCoef_le (J := (S.J : ℝ)) (C0 := S.c.C0) (ca := S.c.ca) (L1 := S.L1) (L2 := S.L2)
    (tr := S.prec h * (16 * S.d1 / dirKLPredTheta))
    (Bδ := (Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2)
    (ϑ := dirKLRepConst)
    (Nat.cast_nonneg _) S.J_le' hC0 hca dirKLRepConst_pos (by linarith [S.L1_ge]) S.L1_le_L2 htr (sq_nonneg _) hBd
  have hK1 : 0 ≤ 256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca) := by positivity
  have hrepnn : 0 ≤ (S.J : ℝ) * (288 * (Real.exp 1 * Real.exp (1 + 1 / (2 * S.L1) +
      S.prec h * (16 * S.d1 / dirKLPredTheta) / 2)) *
      (1 + (Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2) *
      (S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2))) := by
    have := S.L1_pos
    positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL9 : 0 ≤ S.L2 ^ 9 := by positivity
  unfold dirKLPredScoreConst
  calc 256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca) * S.L2 ^ 9 * h * εsc ^ 2 / S.eta +
        (S.J : ℝ) * (288 * (Real.exp 1 * Real.exp (1 + 1 / (2 * S.L1) +
          S.prec h * (16 * S.d1 / dirKLPredTheta) / 2)) *
          (1 + (Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2) *
          (S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2))) * h * εsc ^ 2 / S.eta
      = (256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca) * S.L2 ^ 9) *
          (h * εsc ^ 2 / S.eta) +
        ((S.J : ℝ) * (288 * (Real.exp 1 * Real.exp (1 + 1 / (2 * S.L1) +
          S.prec h * (16 * S.d1 / dirKLPredTheta) / 2)) *
          (1 + (Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2) *
          (S.L2 ^ 2 / (S.c.ca * dirKLRepConst ^ 2)))) * (h * εsc ^ 2 / S.eta) := by ring
    _ ≤ (256 * S.c.C0 ^ 4 * (dirKLCandConst S * Real.exp 2) / (S.X.cCov ^ 2 * S.c.ca) * S.L2 ^ 9) *
          (h * εsc ^ 2 / S.eta) +
        (1152 * Real.exp 3 * S.c.C0 / (S.c.ca * dirKLRepConst ^ 2) * S.L2 ^ 9) * (h * εsc ^ 2 / S.eta) := by
        gcongr
    _ = _ := by ring

end Score

section Rand

variable (S : DirApproxSchedData)

/-- **`𝔏₂ ≤ e^{𝔏₁/4}`**: `𝔏₂ = 𝔏₁^{C_{𝔏₂}}`, `log 𝔏₁ ≤ 2√𝔏₁`, and `64 C_{𝔏₂}² ≤ C_{𝔏₁} ≤ 𝔏₁` (`DirApproxExtra`, `L1 = C_{𝔏₁} 𝔏₀`, `𝔏₀ ≥ 1`). -/
theorem L2_le_exp_quarter : S.L2 ≤ Real.exp (S.L1 / 4) := by
  have hL : 0 < S.L1 := S.L1_pos
  have hcl : 64 * (S.c.CL2 : ℝ) ^ 2 ≤ S.L1 := S.extra.1.trans S.CL1_le_L1
  have hlog : Real.log S.L1 ≤ 2 * Real.sqrt S.L1 := by
    have h1 : Real.log (Real.sqrt S.L1) ≤ Real.sqrt S.L1 - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hL)
    rw [Real.log_sqrt hL.le] at h1
    linarith
  have hsq : 8 * (S.c.CL2 : ℝ) ≤ Real.sqrt S.L1 := by
    have : (8 * (S.c.CL2 : ℝ)) = Real.sqrt ((8 * (S.c.CL2 : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [this]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hL2 : S.L2 = Real.exp ((S.c.CL2 : ℝ) * Real.log S.L1) := by
    have : S.L2 = S.L1 ^ S.c.CL2 := rfl
    rw [this, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [hL2]
  refine Real.exp_le_exp.2 ?_
  have hs : Real.sqrt S.L1 * Real.sqrt S.L1 = S.L1 := Real.mul_self_sqrt hL.le
  have hc0 : (0 : ℝ) ≤ S.c.CL2 := Nat.cast_nonneg _
  have hs0 : 0 ≤ Real.sqrt S.L1 := Real.sqrt_nonneg _
  calc (S.c.CL2 : ℝ) * Real.log S.L1 ≤ (S.c.CL2 : ℝ) * (2 * Real.sqrt S.L1) :=
        mul_le_mul_of_nonneg_left hlog hc0
    _ ≤ (Real.sqrt S.L1 / 8) * (2 * Real.sqrt S.L1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
    _ = S.L1 / 4 := by linear_combination (1 / 4) * hs

variable {S} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι))

include hlo in
/-- **The failure bound of the density comparison, simplified**: `dirKLPredRandBound S h μ ≤ μ(univ) · 280 C₀⁴ 𝔏₂ e^{-𝔏₁/2}`.  The `J (J + 2) 2` quadrature
retention events are at most `24 C₀² 𝔏₁² ≤ 24 C₀⁴ 𝔏₂` (`J ≤ 2 C₀ 𝔏₁`, `𝔏₁² ≤ 𝔏₂`), and the number of score evaluations of the step is at most `256 C₀⁴ 𝔏₂`
(`dirApproxV3KLEvalTotal_le_L2`). -/
theorem dirKLPredRandBound_le_clean :
    dirKLPredRandBound S h μ ≤
      μ univ * ENNReal.ofReal (280 * S.c.C0 ^ 4 * S.L2 * Real.exp (-S.L1 / 2)) := by
  have hC0 := S.c.one_le_C0
  have hL2 := S.L2_pos
  have hJ1 := S.one_le_J_real
  have hcard : (Fintype.card (DirApproxV3KLEval (schedParams S h)) : ℝ) ≤ 256 * S.c.C0 ^ 4 * S.L2 := by
    have h1 : Fintype.card (DirApproxV3KLEval (schedParams S h)) =
        dirApproxV3KLEvalTotal S.J S.J S.J (S.Jval - 1) :=
      dirApproxV3KLEval_card_total (schedParams S h) S.one_le_J
    rw [h1]
    exact S.dirApproxV3KLEvalTotal_le_L2
  have hJn : (((S.J * ((S.J + 2) * 2) : ℕ) : ℝ)) ≤ 24 * S.c.C0 ^ 4 * S.L2 := by
    push_cast
    have hJ := S.J_le'
    have hL1 := S.L1_sq_le_L2
    have hL1p := S.L1_pos
    have hC0sq : S.c.C0 ^ 2 ≤ S.c.C0 ^ 4 := pow_le_pow_right₀ hC0 (by norm_num)
    have h1 : (S.J : ℝ) * ((S.J + 2) * 2) ≤ 6 * (S.J : ℝ) ^ 2 := by nlinarith
    have h2 : (S.J : ℝ) ^ 2 ≤ (2 * S.c.C0 * S.L1) ^ 2 := pow_le_pow_left₀ (by linarith) hJ 2
    have h3 : (2 * S.c.C0 * S.L1) ^ 2 = 4 * S.c.C0 ^ 2 * S.L1 ^ 2 := by ring
    have h4 : S.c.C0 ^ 2 * S.L1 ^ 2 ≤ S.c.C0 ^ 4 * S.L2 := by
      calc S.c.C0 ^ 2 * S.L1 ^ 2 ≤ S.c.C0 ^ 4 * S.L1 ^ 2 := by gcongr
        _ ≤ S.c.C0 ^ 4 * S.L2 := by gcongr
    nlinarith
  have hc1 : (Fintype.card (DirApproxV3KLEval (schedParams S h)) : ℝ≥0∞) ≤
      ENNReal.ofReal (256 * S.c.C0 ^ 4 * S.L2) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard
  have hc2 : (((S.J * ((S.J + 2) * 2) : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal (24 * S.c.C0 ^ 4 * S.L2) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hJn
  have hsum : ((S.J * ((S.J + 2) * 2) : ℕ) : ℝ≥0∞) + (Fintype.card (DirApproxV3KLEval (schedParams S h)) : ℝ≥0∞) ≤
      ENNReal.ofReal (280 * S.c.C0 ^ 4 * S.L2) := by
    refine (add_le_add hc2 hc1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have e0 : dirKLPredRandBound S h μ = (((S.J * ((S.J + 2) * 2) : ℕ) : ℝ≥0∞) +
      (Fintype.card (DirApproxV3KLEval (schedParams S h)) : ℝ≥0∞)) *
        (μ univ * ENNReal.ofReal (Real.exp (-S.L1 / 2))) := by
    unfold dirKLPredRandBound
    rw [show -S.L1 / (2 * 1) = -S.L1 / 2 by rw [mul_one]]
    ring
  rw [e0]
  calc _ ≤ ENNReal.ofReal (280 * S.c.C0 ^ 4 * S.L2) * (μ univ * ENNReal.ofReal (Real.exp (-S.L1 / 2))) := by
        gcongr
    _ = μ univ * ENNReal.ofReal (280 * S.c.C0 ^ 4 * S.L2 * Real.exp (-S.L1 / 2)) := by
        rw [ENNReal.ofReal_mul (p := 280 * S.c.C0 ^ 4 * S.L2) (by positivity)]; ring

include hlo in
/-- **Exponentially small**: `dirKLPredRandBound S h μ ≤ μ(univ) · 280 C₀⁴ e^{-𝔏₁/4}` (`𝔏₂ ≤ e^{𝔏₁/4}`, `L2_le_exp_quarter`). -/
theorem dirKLPredRandBound_le_exp :
    dirKLPredRandBound S h μ ≤ μ univ * ENNReal.ofReal (280 * S.c.C0 ^ 4 * Real.exp (-S.L1 / 4)) := by
  refine (dirKLPredRandBound_le_clean hlo μ).trans ?_
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have hC0 := S.c.one_le_C0
  have h1 := L2_le_exp_quarter S
  have e : Real.exp (S.L1 / 4) * Real.exp (-S.L1 / 2) = Real.exp (-S.L1 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 280 * S.c.C0 ^ 4 * S.L2 * Real.exp (-S.L1 / 2)
      ≤ 280 * S.c.C0 ^ 4 * Real.exp (S.L1 / 4) * Real.exp (-S.L1 / 2) := by gcongr
    _ = 280 * S.c.C0 ^ 4 * Real.exp (-S.L1 / 4) := by rw [mul_assoc, e]

end Rand

/-- **The coefficient is a power of `𝔏₂`** (as `exists_nat_le_L2_pow` of `DirApproxFailMain`): for every admissible schedule there is a natural number `n`, depending only on the number
`dirKLPredScoreConst S` (that is, on `C₀`, `c_a`, `c_cov`), with `K ≤ 𝔏₂ⁿ`; hence `K 𝔏₂⁹ ≤ 𝔏₂^{n+9}`, the manuscript's `𝔏₂^C`. -/
theorem dirKLPredScoreConst_le_pow (S : DirApproxSchedData) :
    ∃ n : ℕ, dirKLPredScoreConst S ≤ S.L2 ^ n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dirKLPredScoreConst S) (one_lt_two : (1 : ℝ) < 2)
  exact ⟨n, hn.le.trans (pow_le_pow_left₀ (by norm_num) (by linarith [S.sixteen_le_L2]) n)⟩

end SqrtDiffusion.Algorithm.DirectApprox
