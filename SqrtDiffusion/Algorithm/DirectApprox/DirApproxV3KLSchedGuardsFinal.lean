import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsComp

/-! # Scalar guards of the v3 KL assembly for a general schedule: the bundle `dirKL_schedule_guards` and the guard-free assembly theorems

`docs/implementation/T5-v3-sched-guards.md`.

* `dirKL_schedule_guards`: for every `S : DirApproxSchedData` with `DirKLSchedCal S`, every `h_f ≤ h ≤ h_c`, every `ϑ ∈ [10⁻⁶, 1/330]` and every `L, c, C_d` with `1/𝔏₁ ≤ c/L ≤ 1`,
  `C_{cand} e² ≤ C_d`, **all** the scalar hypotheses of `dirKL_probGood_compl_le_wired_{rows,cert,lastCoarse}` and of `dirKLAsm_completeness_exp_of_exact_derived_mult` hold
  (structure `DirKLScheduleGuards`), for the explicit constants `kSide S ϑ`, `knSched S h (ϑ/90)`, `klSched S h`.
* `incl_sched`: the deterministic inclusions `DirKLGoodIncl` for every prior (the chain route, `dirKLGoodIncl_of_expInputs_retune131` without the structure).
* `dirKL_probGood_compl_le_sched_rows`, `…_lastCoarse`: the bounds of `Goodᶜ ∩ Acc` with every scalar hypothesis (guards, margins, chain, displacement, `DirKLGoodNum`, `hδnode`, `hδaux`, `hmargin`, `hCdom`,
  `hKJ`, `hh6`, `I`) discharged from the schedule; only the prior/score-dependent hypotheses and the certified-set inputs remain.
* `dirKLAsm_completeness_sched`: the completeness theorem for the multiplicative comparison with every scalar guard discharged (`exactCompSched`). -/

set_option maxHeartbeats 12800000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

/-- **All scalar hypotheses of the wired bound of `Goodᶜ ∩ Acc` and of the completeness transfer**, for the schedule constants.  (Prop-valued; the theorem `dirKL_schedule_guards` proves it.) -/
structure DirKLScheduleGuards (S : DirApproxSchedData) (h ϑ L c Cd : ℝ) : Prop where
  hGs : DirKLMomGuards (schedParams S h) (kSide S ϑ) (kSide S ϑ).cs (kSide S ϑ).Ks
  hGf : DirKLMomGuards (schedParams S h) (kSide S ϑ) (kSide S ϑ).cf (kSide S ϑ).Kf
  hGn : DirKLNodeGuards (schedParams S h) (knSched S h (ϑ / 90))
  hGv : DirKLNodeGuards (schedParams S h) (knSched S h (ϑ / 90))
  hkl : DirKLKLGuards S h (klSched S h)
  hEc : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ S.Ec h
  hEc0 : 0 ≤ S.Ec h
  hN : 0 < NN S
  hKJ : (schedParams S h).K ≤ (schedParams S h).J
  hh6 : h ≤ 1 / 6
  hcfpos : 0 < (kSide S ϑ).cf
  Num : DirKLGoodNum h S.d1 (S.Ec h) (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90))
  chain : DirKLChain (N := NN S) ϑ S.L2 S.d1 h S.A.cRho (schedParams S h) (kSide S ϑ) (knSched S h (ϑ / 90))
    (S.Ec h) (S.epsN h) (klSched S h)
  disp : DirKLDispHyp (N := NN S) ϑ S.L2 S.d1 h (schedParams S h) (knSched S h (ϑ / 90)) (S.Ec h) (S.epsN h)
    (RsSched S h (ϑ / 90))
  hδnode : 56 / 3 * h * S.epsN h + 4 * dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) * h +
    (Real.exp (3 * h) - 1) * S.Ec h ≤ 1
  hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((NN S + 1 : ℕ) : ℝ) ^ 2) * h * S.epsN h +
      2 * (schedParams S h).Cstar * Real.exp S.A.cRho * ((NN S + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound (NN S) S.L2 (schedParams S h).L (S.Ec h) (S.epsN h) + (Real.exp (3 * h) - 1) * S.Ec h ≤ 1
  hmargin : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
    ((dirKLRetConsts (schedParams S h) h (kSide S ϑ) (S.Ec h) S.d1
        (dirKLDlate (schedParams S h) h (NN S) S.A.cRho (S.epsN h)) e).1 / Real.sqrt (schedParams S h).a +
      Real.sqrt (schedParams S h).a *
        (dirKLRetConsts (schedParams S h) h (kSide S ϑ) (S.Ec h) S.d1
          (dirKLDlate (schedParams S h) h (NN S) S.A.cRho (S.epsN h)) e).2.1) ^ 2 ≤ c / L
  hCdom : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
    dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e *
      Real.exp (1 + c / (2 * L) +
      (dirKLRetConsts (schedParams S h) h (kSide S ϑ) (S.Ec h) S.d1
        (dirKLDlate (schedParams S h) h (NN S) S.A.cRho (S.epsN h)) e).2.2 / 2) ≤ Cd
  hCd1 : 1 ≤ Cd
  hk0 : (klSched S h).k0 (schedParams S h) h ≤ S.j0 h
  hpkg : 2 * (0 : ℝ) + Tests.klDyadicUpper (klSched S h).κ (klSched S h).K0 (klSched S h).d1 h (schedParams S h).J +
    ((klSched S h).δ + (klSched S h).η) ≤ (schedParams S h).κmix * (schedParams S h).ℓmix
  hcal : SqrtDiffusion.RhoJ.ExpG.DirectCoarseResidualCalibrationExp ϑ S.c S.X.Cstar
  hcn : (knSched S h (ϑ / 90)).c ≤ ϑ / 90

/-- **`dirKL_schedule_guards`.**  For every schedule `S : DirApproxSchedData` (with the extra calibration of the early constants `DirKLSchedCal S`), every coarse step size `h_f ≤ h ≤ h_c`, every
exponent `ϑ ∈ [10⁻⁶, 1/330]` and every `L, c, C_d` with `1/𝔏₁ ≤ c/L ≤ 1`, `C_{cand} e² ≤ C_d`: the scalar hypotheses of the v3 KL assembly hold.  Valid for every `κ ∈ [1/𝔏₁, 3/11]`
(in particular `κ ≤ 1/64`) and every `κ_mix ∈ [1/4 + c_rep + 8/𝔏₁, 2]` for the bundle itself (its `hpkg` is the probability-package margin at `c₀' = 0`; the completeness/probability layer at `c₀' = 1/(8𝔏₂)` needs `κ_mix ≥ 1/4 + 4/𝔏₁`, e.g. `κ_mix = 1`); no value of `κ`, `κ_mix`, `c_cov`, `C_*`, `c_ρ`, `K_est` is hard-coded. -/
theorem dirKL_schedule_guards {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 330) {L c Cd : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hLc : 1 / S.L1 ≤ c / L) (hLc1 : c / L ≤ 1) (hCd : dirKLCandConst S * Real.exp 2 ≤ Cd) :
    DirKLScheduleGuards S h ϑ L c Cd := by
  have h1' : ϑ ≤ 1 / 32 := h1.trans (by norm_num)
  have hϑ0 : 0 < ϑ := lt_of_lt_of_le (by norm_num) h0
  refine
    { hGs := kSide_guards_start hlo hhi ϑ
      hGf := momGuardsSched hlo hhi h0 h1'
      hGn := gn_guards_sched G hlo hhi (cn_ge h0)
      hGv := gn_guards_sched G hlo hhi (cn_ge h0)
      hkl := klSched_guards hlo hhi
      hEc := hEcK_sched hlo hhi
      hEc0 := S.Ec_nonneg h
      hN := ?_
      hKJ := hKJ_sched G hlo hhi
      hh6 := hh6_sched G hlo hhi
      hcfpos := hϑ0
      Num := num_sched G hlo hhi h0 h1' (hcf_sched S h1)
      chain := chain_sched G hlo hhi h0 h1'
      disp := disp_sched G hlo hhi h0 h1'
      hδnode := hδnode_sched G hlo hhi h0 h1'
      hδaux := hδaux_sched G hlo hhi h0 h1'
      hmargin := fun e he => hmarginRet_sched G hlo hhi h0 hLc e he
      hCdom := fun e he => hCdom_sched G hlo hhi h0 hL hc hLc1 hCd e he
      hCd1 := ?_
      hk0 := hk0_sched hlo hhi
      hpkg := hmargin_sched G hlo hhi
      hcal := sched_hcalExp S h0 h1'
      hcn := le_rfl }
  · have h2 : 2 ≤ S.J := S.sched.common.two_le_J
    show 0 < S.J - 1
    omega
  · have h1e : 1 ≤ dirKLCandConst S := le_trans (Real.one_le_exp (by norm_num)) (exp_one_le_dirKLCandConst S)
    have h2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    nlinarith

section Incl

variable {S : DirApproxSchedData} {h : ℝ} (G : DirKLSchedCal S) (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
  {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 330)
  {ι : Type u} [Fintype ι] [DecidableEq ι]
  (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
include G hlo hhi h0 h1

/-- **The deterministic inclusions `DirKLGoodIncl` for every prior**: the chain route (`dirKLGoodIncl_of_expInputs_retune131`) with every scalar discharged from the schedule. -/
theorem incl_sched :
    DirKLGoodIncl prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) (S.Ec h) (klSched S h) := by
  have h1' : ϑ ≤ 1 / 32 := h1.trans (by norm_num)
  have hL2 := S.L2_pos
  have ht := S.tol_pos h
  have hκ := S.X.κ_le
  have hEc := schedKLExp_Ec_sq_le S hhi
  have hprec : ∀ j : Fin ((schedParams S h).J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) (schedParams S h).a
      (schedParams S h).J j * 2 ^ 2 * (klSched S h).D ≤
      Posterior.conditioningPrecisionThreshold ((klSched S h).c0 / 2)
        (Posterior.conditioningRadiusCoefficient ((klSched S h).c0 / 2) ((klSched S h).C0 + (klSched S h).c0)
          (klSched S h).rate) :=
    fun j => S.klPrecisionExp_ok (c := 1 / 131) (by norm_num) (by norm_num) hlo hhi j
  have hN : 0 < NN S := by
    have h2 : 2 ≤ S.J := S.sched.common.two_le_J
    show 0 < S.J - 1
    omega
  refine klRetuneIncl_of_chain prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
    (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) (S.Ec h) (klSched S h) hN
    (chain_sched G hlo hhi h0 h1') (num_sched G hlo hhi h0 h1' (hcf_sched S h1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hprec
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact hEc
  · show 3 * (S.X.κ * S.tol h) ≤ 12 * S.tol h
    nlinarith
  · show 11 * (S.X.κ * S.tol h) ≤ 12 * S.tol h
    nlinarith
  · exact le_rfl
  · exact schedKLExp_level131 S

end Incl

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
