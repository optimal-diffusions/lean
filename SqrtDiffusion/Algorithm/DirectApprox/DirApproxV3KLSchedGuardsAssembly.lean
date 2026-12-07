import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsFinal

/-! # The v3 KL assembly theorems for a general schedule, with every scalar hypothesis discharged

`docs/implementation/T5-v3-sched-guards.md`.

* `dirKL_probGood_compl_le_sched_rows` (general `h_f ≤ h ≤ h_c`) and `dirKL_probGood_compl_le_sched_lastCoarse` (`h ≤ 2 h_f`): `dirKL_probGood_compl_le_wired_rows` and `…_lastCoarse`
  for `S : DirApproxSchedData` with `DirKLSchedCal S` (and `DirKLSchedCalLast S`): the side family, node and validation constants, forward KL stage, chain, displacement hypotheses,
  `DirKLGoodNum`, `hδnode`, `hδaux`, `hmargin`, `hCdom`, `hKJ`, `hh6`, `hEc`, `hcs`, `hKs`, the guards, `I : DirKLGoodIncl` are all **derived**.  What remains is prior/score dependent
  (`hmu`, `hass`, `hu`, `hyp`, `hd`, `hprior`, the certified sets `R` and their retention `hret`) and the choices `L, c, C_n, B_δ, traceBudget`.
* `dirKLAsm_completeness_sched`: `dirKLAsm_completeness_exp_of_exact_derived_wide_mult` with `A := inputsSched …` and `X := exactCompSched …`: every scalar guard is derived. -/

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

instance rhoJOK_sched (S : DirApproxSchedData) : SqrtDiffusion.RhoJ.RhoJOK S.J S.A.cRho where
  c_pos := S.A.cRho_pos
  c_le_three := by have := S.A.cRho_le_one; linarith
  c_le_J := by
    have h := hcρJ_sched S
    have := hNJ S
    show S.A.cRho ≤ (S.J : ℝ) / 20
    rw [this]; simpa using h
  J_pos := S.sched.common.J_pos

section Rows

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
  {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 330)
  {ι : Type u} [Fintype ι] [DecidableEq ι]
include G hlo hhi h0 h1

/-- **`dirKL_probGood_compl_le_wired_rows` for a general schedule, without scalar hypotheses.**  Parameters: `L, c` with `1/𝔏₁ ≤ c/L ≤ 1`, `C_d = C_{cand} e²`, `ϑ_kl = 1/𝔏₁`
(so `kl.η = ϑ_kl/𝔏₂`), `p = 𝔏₁`, `d⋆ = S.data.dstar`. -/
theorem dirKL_probGood_compl_le_sched_rows
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (hmu : μ ≤ Channel.outputLaw prior s) {δ : ℝ} (hδ : 0 < δ) (hu0 : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ S.data.dstar)
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a
        (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e ≤ umax)
    {L c Cn traceBudget Bδ : ℝ} (hL : 0 < L) (hc : 0 < c) (hLc : 1 / S.L1 ≤ c / L) (hLc1 : c / L ≤ 1)
    (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    {ϑr : ℝ} (R : DirKLRowCerts S h S.A.cRho prior s ϑr)
    (hret : DirKLRowRetained S h S.A.cRho prior s (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
      (hKJ_sched G hlo hhi) score (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) (S.Ec h) (klSched S h)
      barX L c R.set) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) (S.Ec h) (klSched S h))ᶜ ∩
          dirKLAcc (schedParams S h) (schedParams_two_le_J S h) s h score) ≤
      dirKLWiredRhs S h μ (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) S.L1 εsc
        (dirKLCandConst S * Real.exp 2) L c Cn traceBudget Bδ dirKLRepConst := by
  have Gd := dirKL_schedule_guards G hlo hhi h0 h1 hL hc hLc hLc1 (le_refl (dirKLCandConst S * Real.exp 2))
  have h1' : ϑ ≤ 1 / 32 := h1.trans (by norm_num)
  have hϑ0 : 0 < ϑ := lt_of_lt_of_le (by norm_num) h0
  exact dirKL_probGood_compl_le_wired_rows S hlo hhi (schedParams_two_le_J S h) (schedParams_Nval_pos S h) μ prior score
    hscore s (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) (S.Ec h) (klSched S h)
    (incl_sched G hlo hhi h0 h1 prior s score) hmu hδ hu0 hd (by have := S.data.one_le_dstar; linarith)
    (by have := S.L1_pos; positivity) rfl rfl Gd.hGs Gd.hGf Gd.hGn Gd.hGv Gd.hkl rfl rfl rfl Gd.hEc umax εsc hass hu Gd.hCd1
    L c Cn traceBudget Bδ dirKLRepConst hL hc hCn hT hB dirKLRepConst_pos rfl barX hb hyp Gd.Num Gd.hcfpos Gd.hEc0
    Gd.hN Gd.chain Gd.disp Gd.hKJ Gd.hh6 hprior R hret Gd.hδnode Gd.hδaux Gd.hmargin Gd.hCdom

/-- **`dirKL_probGood_compl_le_wired_lastCoarse` for a general schedule, without scalar hypotheses** (`h_f ≤ h ≤ min{h_c, 2 h_f}`; `DirKLSchedCalLast S`: `c_m = 1/32`, `C_m = 16`):
no comparison, retention or scalar hypothesis remains. -/
theorem dirKL_probGood_compl_le_sched_lastCoarse (GLc : DirKLSchedCalLast S)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (hmu : μ ≤ Channel.outputLaw prior s) {δ : ℝ} (hδ : 0 < δ) (hu0 : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ S.data.dstar)
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a
        (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e ≤ umax)
    {L c Cn traceBudget Bδ : ℝ} (hL : 0 < L) (hc : 0 < c) (hLc : 1 / S.L1 ≤ c / L) (hLc1 : c / L ≤ 1)
    (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞) (h2 : h ≤ 2 * S.hF) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) (S.Ec h) (klSched S h))ᶜ ∩
          dirKLAcc (schedParams S h) (schedParams_two_le_J S h) s h score) ≤
      dirKLWiredRhs S h μ (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) S.L1 εsc
        (dirKLCandConst S * Real.exp 2) L c Cn traceBudget Bδ dirKLRepConst := by
  have Gd := dirKL_schedule_guards G hlo hhi h0 h1 hL hc hLc hLc1 (le_refl (dirKLCandConst S * Real.exp 2))
  exact dirKL_probGood_compl_le_wired_lastCoarse S hlo hhi (schedParams_two_le_J S h) (schedParams_Nval_pos S h) μ prior score
    hscore s (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) (S.Ec h) (klSched S h)
    (incl_sched G hlo hhi h0 h1 prior s score) hmu hδ hu0 hd (by have := S.data.one_le_dstar; linarith)
    (by have := S.L1_pos; positivity) rfl rfl Gd.hGs Gd.hGf Gd.hGn Gd.hGv Gd.hkl rfl rfl rfl Gd.hEc umax εsc hass hu Gd.hCd1
    L c Cn traceBudget Bδ dirKLRepConst hL hc hCn hT hB dirKLRepConst_pos rfl barX hb hyp Gd.Num Gd.hcfpos Gd.hEc0
    Gd.hN Gd.chain Gd.disp Gd.hKJ Gd.hh6 hprior GLc.cm_eq GLc.Cm_eq h2 Gd.hδnode Gd.hδaux Gd.hmargin Gd.hCdom

end Rows


section Completeness

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
  {ϑ : ℝ} (h0 : 1 / 10 ^ 6 ≤ ϑ) (h1 : ϑ ≤ 1 / 32)
  (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
include G hlo hhi h0 h1

/-- **The completeness transfer (iii) for a general schedule, every scalar guard discharged.**  `dirKLAsm_completeness_exp_of_exact_derived_wide_mult` with
`A := inputsSched …` (only `hscore`, `hmu`, `fail` are prior-dependent) and `X := exactCompSched …`.  Per-history inputs: the exponential moment `(1/32, 16 d₁)` at the starting point,
the exact-score bounds `B_x ∈ [𝔏₂⁻³, κ L_h/8000]` (covariance at the starting point and mean displacement), `ε ∈ [0, 1/(100 𝔏₂)]` (forward KL), the targets of the exact auxiliary points and
their distance `r ≤ √d₁` from the look-ahead point, the wide certificate `WideCert`, and the usual good-event/non-rejection facts of the history. -/
theorem dirKLAsm_completeness_sched (hscore : Measurable (Function.uncurry score)) (hmu : μ ≤ Channel.outputLaw prior s)
    (fail : DirApproxV3KLFailInputs S h prior μ s score (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90))
      (klSched S h))
    (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      (kSide S ϑ) (knSched S h (ϑ / 90)) (knSched S h (ϑ / 90)) (S.Ec h) (klSched S h))
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S ϑ) (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score (klSched S h) (1 / (8 * S.L2)))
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
        Tests.cachedEulerPoint q.1 (Channel.posteriorMean prior s q.1) (Real.exp (3 * h))‖ ≤ r)
    (hg : WideCert prior S.sched.common.two_le_J s h S.X.Cstar (S.tol h) S.L2 S.d1 q.1 S.J) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  dirKLAsm_completeness_exp_of_exact_derived_wide_mult S prior μ s score G.compBounds
    (inputsSched G hlo hhi h0 h1 prior μ s score hscore hmu fail) hlo hhi q hgood hrej hrejKL
    (exactCompSched G hlo hhi prior s score q hBx0 hBx1 hε0 hε1 hr hmS hstartX hlookX hKLX hauxX hauxD)
    (fun _ _ => rfl) (le_of_eq rfl) hg

end Completeness

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
