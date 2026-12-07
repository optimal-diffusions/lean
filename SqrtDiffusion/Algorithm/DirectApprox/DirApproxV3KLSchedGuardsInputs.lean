import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsKL

/-! # Scalar guards of the v3 KL assembly for a general schedule: `DirApproxV3KLAsmExpInputs` from the schedule

`docs/implementation/T5-v3-sched-guards.md`.  `inputsSched` builds `DirApproxV3KLAsmExpInputs S h prior μ s score (J-1) ϑ` for **every**
`S : DirApproxSchedData` with `DirKLSchedCal S`, every `h_f ≤ h ≤ h_c`, every `ϑ ∈ [10⁻⁶, 1/32]` and every prior, from the three genuinely prior-dependent fields only:
`hscore` (measurability of the score), `hmu` (`μ ≤ q_s`) and `fail : DirApproxV3KLFailInputs …` (the probability layer, item (ii)).  Every scalar field (side family `kSide S ϑ`,
node and validation constants `knSched S h (ϑ/90)`, `Rs = RsSched`, forward KL stage `klSched`, `hEcK`, `hκL`, `hh2`, `hcρJ`, the budgets `hKn, hKv`, `hεnB, hεv`, `hcal`, ...) is
discharged from the schedule.  This is the general-schedule version of `inputsSmallθ` of `DirApproxV3KLSmallWitness`. -/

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

section Small

variable {S : DirApproxSchedData} {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
include hlo hhi

theorem hEcK_sched : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ S.Ec h := by
  unfold DirApproxSchedData.Ec Tests.approxMomProbeOffset
  have hs := Tests.approxMomProbeSlope_nonneg (S.prec h) S.L1 (1 / 32) S.X.κp (by norm_num)
    (by linarith [S.X.κp_gt])
  have h1 : 0 ≤ Tests.approxMomProbeSlope (S.prec h) S.L1 (1 / 32) S.X.κp * Real.exp (-(1 / 32) * Real.sqrt S.d2 ^ 2 / 8) :=
    mul_nonneg hs (Real.exp_pos _).le
  have h2 : 0 ≤ Tests.approxMomProbeSlope (S.prec h) S.L1 (1 / 32) S.X.κp * (3 * (S.X.κ * S.tol h)) := by
    have := S.X.κ_pos; have := S.tol_pos h
    exact mul_nonneg hs (by positivity)
  linarith

theorem hh2_sched : h ≤ 1 / 2 := by
  have h3 := S.three_h_le_log_two hlo hhi
  have := Real.log_two_lt_d9
  linarith

theorem hκL_sched : 4 * h * (3 * max 1 (632 * (12 * S.tol h))) ≤ 1 / 4 := by
  have hh := h_pos hlo hhi
  have ht1 := tol_ge_one hlo hhi
  have hLle : 3 * max 1 (632 * (12 * S.tol h)) ≤ 23000 * S.tol h := by
    have : max 1 (632 * (12 * S.tol h)) = 632 * (12 * S.tol h) := max_eq_right (by linarith)
    rw [this]; linarith
  have := S.h_mul_L_le_small' hh hLle
  nlinarith

end Small

theorem hcρJ_sched (S : DirApproxSchedData) : S.A.cRho ≤ ((NN S + 1 : ℕ) : ℝ) / 20 := by
  have h1 := S.A.cRho_le_one
  have h2 : (S.J : ℝ) ≥ S.c.C0 * S.L1 := (S.sched.common.J_bounds).1
  have h3 := S.c.one_le_C0
  have h4 := S.L1_ge
  have : ((NN S + 1 : ℕ) : ℝ) = (S.J : ℝ) := by rw [← hNJ S]
  rw [this]; nlinarith

section Cons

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

end Cons

section Inputs

variable {S : DirApproxSchedData} {h : ℝ} (G : DirKLSchedCal S) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
  {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32)
  (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))

/-- **`DirApproxV3KLAsmExpInputs` for every schedule, every `h ∈ [h_f, h_c]`, every `ϑ ∈ [10⁻⁶, 1/32]` and every prior**: every scalar field is a theorem of the schedule; the prior-dependent
fields `hscore`, `hmu`, `fail` are the arguments.  (`fail` is item (ii), the probability layer: `DirApproxV3KLFailInputs` for the chosen constants.) -/
def inputsSched (hscore : Measurable (Function.uncurry score)) (hmu : μ ≤ Channel.outputLaw prior s)
    (fail : DirApproxV3KLFailInputs S h prior μ s score (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90))
      (klSched S h)) :
    DirApproxV3KLAsmExpInputs S h prior μ s score (NN S) ϑ where
  hϑlo := (by unfold SqrtDiffusion.RhoJ.ExpG.thetaLo; norm_num : SqrtDiffusion.RhoJ.ExpG.thetaLo ≤ 1 / 10 ^ 6).trans h0
  hϑhi := h1
  hNJ := hNJ S
  hscore := hscore
  hmu := hmu
  hcρJ := hcρJ_sched S
  k := kSide S ϑ
  hGs := kSide_guards_start hlo hhi ϑ
  hGf := momGuardsSched hlo hhi h0 h1
  hkc := rfl
  hstart_exp := ⟨h1, le_rfl⟩
  hexp_chain := ⟨le_rfl, le_rfl⟩
  kn := knSched S h (ϑ / 90)
  kv := knSched S h (ϑ / 90)
  hGn := gn_guards_sched G hlo hhi (cn_ge h0)
  hGv := gn_guards_sched G hlo hhi (cn_ge h0)
  hknc := rfl
  hkvc := rfl
  hκn := by have := S.X.κp_gt; show 0 ≤ S.X.κp; linarith
  hcn0 := cn_pos h0
  hcn := le_rfl
  hκv := by have := S.X.κp_gt; show 0 ≤ S.X.κp; linarith
  hcv0 := cn_pos h0
  hcv := le_rfl
  hKn := hKn_sched S h (by linarith [show (0:ℝ) ≤ 1 / 10 ^ 6 by norm_num]) h1
  hKv := hKn_sched S h (by linarith [show (0:ℝ) ≤ 1 / 10 ^ 6 by norm_num]) h1
  hεnB := hεnB_sched G hlo hhi _ rfl rfl rfl rfl (cn_ge h0)
  hεv := hεnB_sched G hlo hhi _ rfl rfl rfl rfl (cn_ge h0)
  hEcK := hEcK_sched hlo hhi
  Rs := RsSched S h (ϑ / 90)
  hK1 := Knode_ge_one S h
  hRs := Real.sqrt_nonneg _
  hKR := hKR_sched S h (cn_ge h0) (cn_le h1)
  hradius := hrad_sched S h (cn_ge h0) (cn_le h1)
  hD := hD_sched G hlo hhi (cn_ge h0) (cn_le h1)
  hDq := hDq_sched G hlo hhi (cn_ge h0)
  hκL := hκL_sched hlo hhi
  hh2 := hh2_sched hlo hhi
  kl := klSched S h
  hkl := klSched_guards hlo hhi
  hk0 := hk0_sched hlo hhi
  hcal := sched_hcalExp S h0 h1
  hJc := S.sched.common.J_pos
  fail := fail

end Inputs

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
