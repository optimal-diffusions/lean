import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsCert

/-!
# The bound of `Goodᶜ ∩ Acc` with the exact-score comparison supplied from certificates `RhoGood`

`docs/implementation/T5-v3-dom-wire-cls.md`.  `dirKL_probGood_compl_le_wired_derived` with the inputs `hE, hA, hN', hV, hqS` replaced by

* the schedule facts of `S : DirApproxSchedData` (window `h_f ≤ h ≤ h_c`; admissible `SchedBridgeData`, calibration and `32 ≤ C_*` are read from `S`);
* the certified sets by rows `R : DirKLRowCerts` (certificates `RhoGood ϑ … z m` on `T_m`);
* the retention clause `DirKLRowRetained`: every history retained at a later slot `e` starts in `T_{row e}` (the manuscript's weight `w(z)` of the restricted
  measure of starting points; produced by soundness of the accepted tests on approximate scores).

Three theorems: `dirKL_probGood_compl_le_wired_rows` (general `h`; hypotheses `R` and `DirKLRowRetained`), `dirKL_probGood_compl_le_wired_cert` (one set `DirKLCertSet`; the
retention is **derived** from the start-certificate containment by `dirKL_hqS_of_startSet`), and `dirKL_probGood_compl_le_wired_lastCoarse` (last coarse scale; the certified set
is **constructed** from the starting moment event: no comparison hypothesis remains).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

section Final

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem dirKLLate_ne {P : DirApproxParams} {e : DirApproxV3KLEval P} (he : dirKLLate P e) :
    e.1 ≠ .cache ∧ e.1 ≠ .startCov := by
  obtain ⟨σ, i⟩ := e
  cases σ <;> first | exact absurd he id | exact ⟨by nofun, by nofun⟩

/-- **The retention clause of the certified sets by rows**: every history retained at a late evaluation `e` (`dirKLLate`: auxiliary point, node of round `≥ 1`, validation node)
starts in the certified set `T_{row e}`.  (The Euler points and the nodes of round `0` need only the starting certificates `R0Start`, derived from the accepted starting
test: `dirKL_hqS_of_startSet`.) -/
def DirKLRowRetained (S : DirApproxSchedData) (h : ℝ) (cρ : ℝ) [RhoJ.RhoJOK S.J cρ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s : ℝ) (hJ : 2 ≤ (schedParams S h).J)
    (hNv : 0 < (schedParams S h).Nval) (hKJ : (schedParams S h).K ≤ (schedParams S h).J)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
    (kl : DirKLKLParams) (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (L c : ℝ)
    (Sm : ℕ → Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ e : DirApproxV3KLEval (schedParams S h), dirKLLate (schedParams S h) e →
    ∀ q ∈ dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl
      (dirKLGoodRetKL S h prior score s barX ∩
        dirKLRetOwnAll prior (schedParams S h) hJ hNv s h score
          (dirKLExactMap prior (schedParams S h) hJ hNv s h cρ hKJ) L c) e,
      q.1 ∈ Sm (dirKLRow (schedParams S h) e)

/-- The right-hand side of the bound of `Goodᶜ ∩ Acc` (as in `dirKL_probGood_compl_le_wired_derived`). -/
def dirKLWiredRhs (S : DirApproxSchedData) (h : ℝ) (μ : Measure (EuclideanSpace ℝ ι)) (k : DirKLConsts)
    (kn kv : DirKLNodeConsts) (p εsc Cd L c Cn traceBudget Bδ ϑ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-p)) +
      μ univ * (∑ σ, dirKLStageBudget (schedParams S h) k σ + dirKLNodeBudgetSum (schedParams S h) kn +
        dirKLValBudgetSum (schedParams S h) kv +
        ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) +
      (ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta)) +
      (((S.J * ((S.J + 2) * 2) : ℕ) : ℝ≥0∞) * (μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) +
        (Fintype.card (DirApproxV3KLEval (schedParams S h)) : ℝ≥0∞) *
          (μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))))

/-- **The bound of `Goodᶜ ∩ Acc` with the exact-score comparison supplied by the certified sets by rows** (general coarse step `h_f ≤ h ≤ h_c`).  The comparison
hypotheses `hE, hA, hN', hV` of `dirKL_probGood_compl_le_wired_derived` are derived from `R : DirKLRowCerts` (`dirKL_hnom_of_rows`); `hqS` is the retention
clause `hret : DirKLRowRetained …`.  Constants: `C_E = e`, `C_A = e^{3/2}`, `C_N = C_V = e^{1 + 624 C(2)(C₀+1)⁴}`. -/
theorem dirKL_probGood_compl_le_wired_rows (S : DirApproxSchedData) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)
    (I : DirKLGoodIncl prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)
    (hmu : μ ≤ Channel.outputLaw prior s) {δ dstar p : ℝ} (hδ : 0 < δ) (hu0 : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar) (hdstar : 0 ≤ dstar) (hp : 0 ≤ p)
    (hcs : k.cs = 1 / 32) (hKs : k.Ks = 16 * (dstar + p))
    (hGs : DirKLMomGuards (schedParams S h) k k.cs k.Ks) (hGf : DirKLMomGuards (schedParams S h) k k.cf k.Kf)
    (hGn : DirKLNodeGuards (schedParams S h) kn) (hGv : DirKLNodeGuards (schedParams S h) kv)
    (hkl : DirKLKLGuards S h kl)
    (hkc : k.cCov = S.X.cCov) (hknc : kn.cCov = S.X.cCov) (hkvc : kv.cCov = S.X.cCov)
    (hEc : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ Ec)
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e ≤ umax)
    {Cd : ℝ} (hCd1 : 1 ≤ Cd)
    (L c Cn traceBudget Bδ ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (hϑ : 0 < ϑ) (hη : kl.η = ϑ / S.L2)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    -- the chain and the scalar guards
    (Num : DirKLGoodNum h S.d1 Ec k kn kv) (hcfpos : 0 < k.cf) (hEc0 : 0 ≤ Ec)
    {ϑ' : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ} [RhoJ.RhoJOK S.J cρ]
    (C : DirKLChain (N := N) ϑ' b S.d1 h cρ (schedParams S h) k kn Ec εn kl)
    (Dh : DirKLDispHyp (N := N) ϑ' b S.d1 h (schedParams S h) kn Ec εn R')
    (hKJ : (schedParams S h).K ≤ (schedParams S h).J) (hh6 : h ≤ 1 / 6)
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    -- the exact-score comparison: certified sets by rows, and their retention
    {ϑr : ℝ} (R : DirKLRowCerts S h cρ prior s ϑr)
    (hret : DirKLRowRetained S h cρ prior s hJ hNv hKJ score k kn kv Ec kl barX L c R.set)
    (hδnode : 56 / 3 * h * εn + 4 * dirWireDataBound N b (schedParams S h).L Ec εn * h +
      (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound N b (schedParams S h).L Ec εn + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hmargin : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ((dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).1 /
          Real.sqrt (schedParams S h).a +
        Real.sqrt (schedParams S h).a *
          (dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.1) ^ 2 ≤ c / L)
    (hCdom : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e *
        Real.exp (1 + c / (2 * L) +
        (dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.2 / 2) ≤ Cd) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((dirKLAsmGood prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)ᶜ ∩
          dirKLAcc (schedParams S h) hJ s h score) ≤
      dirKLWiredRhs S h μ k kn kv p εsc Cd L c Cn traceBudget Bδ ϑ := by
  classical
  have hh : 0 ≤ h := (S.sched.hF_pos.trans_le hlo).le
  have hupper : 3 * h ≤ Real.log 2 := S.three_h_le_log_two hlo hhi
  have hJ' : 2 ≤ S.J := S.sched.common.two_le_J
  have hNv' : 0 < (schedParams S h).Nval := hNv
  have hp2 : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hnom := dirKL_hnom_of_rows S cρ prior hlo hhi hJ hNv hKJ hprior s R μ hmu
  have ha : 0 < (schedParams S h).a := S.prec_pos h
  have hcspos : 0 < k.cs := by rw [hcs]; norm_num
  have hKs0 : 0 ≤ k.Ks := by rw [hKs]; positivity
  set T := dirKLExactMap prior (schedParams S h) hJ hNv s h cρ hKJ with hTdef
  have hTm : ∀ e, Measurable (T e) := measurable_dirKLExactMap prior (schedParams S h) hJ hNv s h hp2 cρ hKJ
  set RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
    dirKLGoodRetKL S h prior score s barX ∩ dirKLRetOwnAll prior (schedParams S h) hJ hNv s h score T L c with hRetAll
  have hqS' : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ∀ q ∈ dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll e,
        q.1 ∈ dirKLSsetRows (schedParams S h) (dirKLStartSet S h prior s) R.set e := by
    intro e he q hq
    have hstart : ∀ hes : e.1 ≠ .startCov, q.1 ∈ dirKLStartSet S h prior s := fun hes =>
      dirKL_hqS_of_startSet prior Num (dirKLStartSet S h prior s)
        (fun z h1 h2 => dirKLStartSet_of_cert S h prior s h1 h2) RetAll e he hes q hq
    obtain ⟨σ, i⟩ := e
    cases σ with
    | cache => exact absurd rfl he
    | startCov => exact mem_univ _
    | eulerCov l => exact hstart (by nofun)
    | node kk i' j =>
      by_cases hk0 : kk.val = 0
      · show q.1 ∈ (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1))
        have hset : (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1)) =
            dirKLStartSet S h prior s := by simp [hk0]
        rw [hset]
        exact hstart (by nofun)
      · have hset : (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1)) =
            R.set (kk.val - 1) := by simp [hk0]
        show q.1 ∈ (if kk.val = 0 then dirKLStartSet S h prior s else R.set (kk.val - 1))
        rw [hset]
        exact hret ⟨.node kk i' j, i⟩ (Nat.pos_of_ne_zero hk0) q hq
    | auxCov kk pt => exact hret ⟨.auxCov kk pt, i⟩ trivial q hq
    | validation i' j => exact hret ⟨.validation i' j, i⟩ trivial q hq
  have hC0 : ∀ e, 0 ≤ dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e := by
    intro e
    obtain ⟨σ, i⟩ := e
    have h1 := (Real.exp_pos 1).le
    have h2 := (Real.exp_pos (3 / 2)).le
    have h3 : 0 ≤ dirKLCandConst S := (Real.exp_pos _).le
    cases σ <;> simp [dirKLC0, h1, h2, h3]
  have hdomW := dirKL_hdomW_of_comparison_derived prior (schedParams S h) hJ hNv s h score k kn kv Ec kl S.d1 hscore μ hmu
    hN C Dh Num hKJ hh6 hp2 hcfpos hcspos ha hEc0 hKs0 RetAll L c Cd hL hc0 hCd1
    (dirKLSsetRows (schedParams S h) (dirKLStartSet S h prior s) R.set)
    (measurableSet_dirKLSsetRows _ (measurableSet_dirKLStartSet S h prior s) R.meas)
    (dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S)) hC0 hnom hqS'
    hδnode hδaux (fun q hq e he => hq.2 e he) hmargin hCdom
  have hCd0 : 0 ≤ Cd := by linarith
  have hEval : (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
      (dirKLGoodRetKL S h prior score s barX ∩ RetAllᶜ) ≤
      (Fintype.card (DirApproxV3KLEval (schedParams S h)) : ℝ≥0∞) *
        (μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) := by
    refine le_trans (measure_mono ?_) (dirKL_retOwnAll_compl_le prior (schedParams S h) hJ hNv s h score hscore μ T hTm L c
      hL hc0)
    intro q hq hqall
    exact hq.2 ⟨hq.1, hqall⟩
  exact dirKL_probGood_compl_le_split S hh hupper hJ hNv μ prior score hscore s k kn kv Ec kl I hmu hδ hu0 hd hp hcs hKs hGs
    hGf hGn hGv hkl hkc hknc hkvc hEc RetAll umax εsc hass hu hCd0 hdomW L c Cn traceBudget Bδ ϑ hL hc0 hCn hT hB hϑ hη barX hb
    hyp (fun q hq => hq.1) hEval

/-- **The bound of `Goodᶜ ∩ Acc` with one certified set `S₀ : DirKLCertSet`** (`RhoGood ϑr … J` on `S₀`, and `S₀ ⊇` the start-certificate set).  The retention `hqS`
is **derived** from the containment (`dirKL_hqS_of_startSet`, i.e. from the accepted starting test and the starting event). -/
theorem dirKL_probGood_compl_le_wired_cert (S : DirApproxSchedData) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)
    (I : DirKLGoodIncl prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)
    (hmu : μ ≤ Channel.outputLaw prior s) {δ dstar p : ℝ} (hδ : 0 < δ) (hu0 : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar) (hdstar : 0 ≤ dstar) (hp : 0 ≤ p)
    (hcs : k.cs = 1 / 32) (hKs : k.Ks = 16 * (dstar + p))
    (hGs : DirKLMomGuards (schedParams S h) k k.cs k.Ks) (hGf : DirKLMomGuards (schedParams S h) k k.cf k.Kf)
    (hGn : DirKLNodeGuards (schedParams S h) kn) (hGv : DirKLNodeGuards (schedParams S h) kv)
    (hkl : DirKLKLGuards S h kl)
    (hkc : k.cCov = S.X.cCov) (hknc : kn.cCov = S.X.cCov) (hkvc : kv.cCov = S.X.cCov)
    (hEc : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ Ec)
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e ≤ umax)
    {Cd : ℝ} (hCd1 : 1 ≤ Cd)
    (L c Cn traceBudget Bδ ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (hϑ : 0 < ϑ) (hη : kl.η = ϑ / S.L2)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    -- the chain and the scalar guards
    (Num : DirKLGoodNum h S.d1 Ec k kn kv) (hcfpos : 0 < k.cf) (hEc0 : 0 ≤ Ec)
    {ϑ' : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ} [RhoJ.RhoJOK S.J cρ]
    (C : DirKLChain (N := N) ϑ' b S.d1 h cρ (schedParams S h) k kn Ec εn kl)
    (Dh : DirKLDispHyp (N := N) ϑ' b S.d1 h (schedParams S h) kn Ec εn R')
    (hKJ : (schedParams S h).K ≤ (schedParams S h).J) (hh6 : h ≤ 1 / 6)
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    -- the exact-score comparison: one certified set
    {ϑr : ℝ} (R : DirKLCertSet S h cρ prior s ϑr)
    (hδnode : 56 / 3 * h * εn + 4 * dirWireDataBound N b (schedParams S h).L Ec εn * h +
      (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound N b (schedParams S h).L Ec εn + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hmargin : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ((dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).1 /
          Real.sqrt (schedParams S h).a +
        Real.sqrt (schedParams S h).a *
          (dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.1) ^ 2 ≤ c / L)
    (hCdom : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e *
        Real.exp (1 + c / (2 * L) +
        (dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.2 / 2) ≤ Cd) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((dirKLAsmGood prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)ᶜ ∩
          dirKLAcc (schedParams S h) hJ s h score) ≤
      dirKLWiredRhs S h μ k kn kv p εsc Cd L c Cn traceBudget Bδ ϑ := by
  refine dirKL_probGood_compl_le_wired_rows S hlo hhi hJ hNv μ prior score hscore s k kn kv Ec kl I hmu hδ hu0 hd hdstar hp hcs hKs hGs hGf
    hGn hGv hkl hkc hknc hkvc hEc umax εsc hass hu hCd1 L c Cn traceBudget Bδ ϑ hL hc0 hCn hT hB hϑ hη barX hb hyp Num hcfpos hEc0 hN C Dh
    hKJ hh6 hprior R.toRows ?_ hδnode hδaux hmargin hCdom
  intro e hlate q hq
  obtain ⟨he, hes⟩ := dirKLLate_ne hlate
  exact dirKL_hqS_of_startSet prior Num R.set R.start_sub _ e he hes q hq

/-- **The bound of `Goodᶜ ∩ Acc` at the last coarse scale `h_f ≤ h ≤ min{h_c, 2 h_f}`: no comparison hypothesis remains.**  The certified set is
`{z | PosteriorExpMoment prior s z (1/32) (16 d₁)}` (`DirKLCertSet.ofLastCoarse`, `lem:last-coarse-acceptance`), the comparison supplied by
`dirKL_hnom_of_rows` and the retention by the start-certificate containment. -/
theorem dirKL_probGood_compl_le_wired_lastCoarse (S : DirApproxSchedData) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)
    (I : DirKLGoodIncl prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)
    (hmu : μ ≤ Channel.outputLaw prior s) {δ dstar p : ℝ} (hδ : 0 < δ) (hu0 : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar) (hdstar : 0 ≤ dstar) (hp : 0 ≤ p)
    (hcs : k.cs = 1 / 32) (hKs : k.Ks = 16 * (dstar + p))
    (hGs : DirKLMomGuards (schedParams S h) k k.cs k.Ks) (hGf : DirKLMomGuards (schedParams S h) k k.cf k.Kf)
    (hGn : DirKLNodeGuards (schedParams S h) kn) (hGv : DirKLNodeGuards (schedParams S h) kv)
    (hkl : DirKLKLGuards S h kl)
    (hkc : k.cCov = S.X.cCov) (hknc : kn.cCov = S.X.cCov) (hkvc : kv.cCov = S.X.cCov)
    (hEc : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ Ec)
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e ≤ umax)
    {Cd : ℝ} (hCd1 : 1 ≤ Cd)
    (L c Cn traceBudget Bδ ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (hϑ : 0 < ϑ) (hη : kl.η = ϑ / S.L2)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    -- the chain and the scalar guards
    (Num : DirKLGoodNum h S.d1 Ec k kn kv) (hcfpos : 0 < k.cf) (hEc0 : 0 ≤ Ec)
    {ϑ' : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ} [RhoJ.RhoJOK S.J cρ]
    (C : DirKLChain (N := N) ϑ' b S.d1 h cρ (schedParams S h) k kn Ec εn kl)
    (Dh : DirKLDispHyp (N := N) ϑ' b S.d1 h (schedParams S h) kn Ec εn R')
    (hKJ : (schedParams S h).K ≤ (schedParams S h).J) (hh6 : h ≤ 1 / 6)
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    -- the last coarse scale (`lem:last-coarse-acceptance`): no comparison hypothesis
    (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) (h2 : h ≤ 2 * S.hF)
    (hδnode : 56 / 3 * h * εn + 4 * dirWireDataBound N b (schedParams S h).L Ec εn * h +
      (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound N b (schedParams S h).L Ec εn + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    (hmargin : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      ((dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).1 /
          Real.sqrt (schedParams S h).a +
        Real.sqrt (schedParams S h).a *
          (dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.1) ^ 2 ≤ c / L)
    (hCdom : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≠ .cache →
      dirKLC0 (schedParams S h) (Real.exp 1) (Real.exp (3 / 2)) (dirKLCandConst S) (dirKLCandConst S) e *
        Real.exp (1 + c / (2 * L) +
        (dirKLRetConsts (schedParams S h) h k Ec S.d1 (dirKLDlate (schedParams S h) h N cρ εn) e).2.2 / 2) ≤ Cd) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((dirKLAsmGood prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)ᶜ ∩
          dirKLAcc (schedParams S h) hJ s h score) ≤
      dirKLWiredRhs S h μ k kn kv p εsc Cd L c Cn traceBudget Bδ ϑ := by
  refine dirKL_probGood_compl_le_wired_cert S hlo hhi hJ hNv μ prior score hscore s k kn kv Ec kl I hmu hδ hu0 hd hdstar hp hcs hKs hGs hGf
    hGn hGv hkl hkc hknc hkvc hEc umax εsc hass hu hCd1 L c Cn traceBudget Bδ ϑ hL hc0 hCn hT hB hϑ hη barX hb hyp Num hcfpos hEc0 hN C Dh
    hKJ hh6 hprior (DirKLCertSet.ofLastCoarse S h cρ prior s hcm hCm hlo hhi h2) hδnode hδaux hmargin hCdom

end Final

end SqrtDiffusion.Algorithm.DirectApprox
