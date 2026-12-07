import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodProb

/-!
# The good event of the v3 KL assembly: the first score failure with the weaker localization, and the bound of `Goodᶜ ∩ Acc`

`docs/implementation/T5-v3-good-event.md`.

* `dirKLGood_firstScoreFailure`: `dirKLAsm_firstScoreFailure` with the retained events `dirKLGoodRetE` (localization without the forward KL part at the last
  Euler slot);
* `dirKL_probGood_compl_le`: the probability of the bad event `Goodᶜ ∩ Acc` is at most the starting localization failure `e^{-p}`, plus the delivered false
  acceptance budgets, plus the score failure bounds on `RetAll`, plus the probability of `RetAllᶜ`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Incl

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

/-- **The deterministic inclusions** of `dirKLGood_compl_subset`, one for each slot class: a history retained at a slot has the localization (without the
forward KL part) and the anchor accuracy of the slot, and at the last Euler slot the forward KL localization follows from the conclusion of the slot. -/
structure DirKLGoodIncl : Prop where
  startAnc : ∀ q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι,
    q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl .startCov →
      q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv .startCov
  euler : ∀ (l : Fin (P.J + 1)) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι),
    q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov l) →
      q ∈ dirKLGoodLoc prior P hJ s h score k kl (.eulerCov l) ∧
        q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.eulerCov l)
  last : ∀ q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι,
    q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov (Fin.last P.J)) →
      q ∈ dirKLConclSet prior P hJ s h score Ec (.eulerCov (Fin.last P.J)) →
        dirKLKLLocFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 q.1
  aux : ∀ (kk : Fin P.K) (pt : Posterior.HullIndex P.J) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι),
    q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.auxCov kk pt) →
      q ∈ dirKLGoodLoc prior P hJ s h score k kl (.auxCov kk pt) ∧
        q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.auxCov kk pt)
  node : ∀ (kk : Fin P.K) (i j : Fin P.J) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι),
    q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.node kk i j) →
      q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.node kk i j)
  val : ∀ (i : Fin P.J) (j : Fin (P.Nval + 1)) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι),
    q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.validation i j) →
      q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.validation i j)

variable {prior P hJ hNv s h score k kn kv Ec kl}

/-- **The decomposition of `Goodᶜ ∩ Acc`** from the packaged inclusions. -/
theorem DirKLGoodIncl.compl_subset (I : DirKLGoodIncl prior P hJ hNv s h score k kn kv Ec kl) :
    (dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)ᶜ ∩ dirKLAcc P hJ s h score ⊆
      (dirKLAsmLoc prior P hJ s h score k kl .startCov)ᶜ ∪ dirKLGoodDeliv prior P hJ hNv s h score k kn kv Ec kl ∪
        dirKLGoodScoreBucket prior P hJ hNv s h score k kn kv Ec kl :=
  dirKLGood_compl_subset prior I.startAnc I.euler I.last I.aux I.node I.val

/-- **The deterministic inclusions hold** under the chain hypotheses at the exponent `ϑ`, the scalar facts `DirKLGoodNum` and the numerical conditions of the forward
KL localization.  This is the inclusion `{starting localization} ∩ {cache accurate} ∩ {earlier certificates} ⊆ {Loc, Anc at the Euler, auxiliary, node
slots}` of the review finding F5, in the exponent-generic chain. -/
theorem dirKLGoodIncl_of_chain {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b d1 cρ εn : ℝ}
    (C : SqrtDiffusion.RhoJ.ExpG.DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl)
    (Num : DirKLGoodNum h d1 Ec k kn kv)
    (hκs : kl.κ ≤ k.cs) (hKs : k.Ks ≤ kl.K0)
    (hcache2 : Ec ^ 2 ≤ kl.d1) (hd1L : kl.d1 ≤ kl.L)
    (hcov : 3 * (P.κmom * P.L) ≤ kl.L) (hnodeL : 11 * (P.κmom * P.L) ≤ kl.L)
    (hc0 : kl.c0 ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1))
    (hD : 16 * d1 ≤ kl.C0 * kl.D)
    (hprec : ∀ j : Fin (P.J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) P.a P.J j * 2 ^ 2 * kl.D ≤
      Posterior.conditioningPrecisionThreshold (kl.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (kl.c0 / 2) (kl.C0 + kl.c0) kl.rate)) :
    DirKLGoodIncl prior P hJ hNv s h score k kn kv Ec kl where
  startAnc q hret := by
    have hcache := dirKLGood_retained_cache prior hret dirKLGood_cache_lt_start
    have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
    have := Num.hRs
    have h0 : 0 ≤ Real.sqrt (17 * d1) := Real.sqrt_nonneg _
    exact dirKLGood_start_anc prior hret (by linarith)
  euler l q hret := dirKLGood_euler_inc prior Num l hret
  last q hret hconc := dirKLGood_last_locFull' prior Num hret hconc hκs hKs hcache2 hd1L hcov hnodeL hc0 hD hprec
  aux kk pt q hret := dirKLGood_aux_inc prior hN C Num kk pt hret
  node kk i j q hret := dirKLGood_node_anc prior hN C Num kk i j hret
  val i j q hret := dirKLGood_val_anc prior hN C Num i j hret

end Incl

section Schedule

open DirApproxSchedData

variable {ι : Type u} [Fintype ι]

/-- **Item (ii) of `prop:predictor-certificate` for the coarse step of the forward KL program under `eq:schedule`** (weighted first
prescribed-score failure).  On the retention event `RetAll`, the histories at which the first exception is a failure of the prescribed
score errors (a retained slot whose localization and anchor accuracy hold but whose score condition fails) have mass at most

`(256 C₀⁴ C_dom/(c_cov² c_a)) 𝔏₂⁹ h̄ ε_sc²/η` (the evaluations: cache, probes, nodes, validation estimates)
`+ J_cov (288 C_dom'(1+B_δ) 𝔏₂²/(c_a ϑ²)) h̄ ε_sc²/η` (the median score error of the forward KL statistic: the replica term).

Hypotheses (none derived here): the score error assumption `hass` at the query times (`hu`), the domination `hdom` of the restricted query law of
every evaluation on `retainedE e` (tag (b); for the cache it is `μ ≤ q_s`, `cache_domination`), the pre-draw hypotheses `hyp` of
`lem:forward-kl-score`, and the retention events (`RetAll`, whose complement is the density-ratio exceptional probability, a T8 input). -/
theorem dirKLGood_firstScoreFailure (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)
    (hkc : k.cCov = S.X.cCov) (hknc : kn.cCov = S.X.cCov) (hkvc : kv.cCov = S.X.cCov)
    (hEc : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ Ec)
    (RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι))
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e ≤ umax)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdom : ∀ e : DirApproxV3KLEval (schedParams S h),
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll e)
        (dirKLAsmEvalQuery (schedParams S h) hJ hNv s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e))
    (L c Cn traceBudget Bδ ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (hϑ : 0 < ϑ) (hη : kl.η = ϑ / S.L2)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    (hRet : ∀ q ∈ RetAll, (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j) ∈
      Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
        (fun z => dirApproxV3Cache score s z) barX) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((⋃ σ, dirKLAsmRetained prior (schedParams S h) hJ hNv s h score k kn kv Ec kl σ ∩
            dirKLGoodLoc prior (schedParams S h) hJ s h score k kl σ ∩
            dirKLAsmAnc prior (schedParams S h) hJ hNv s h score k kn kv σ ∩
            (dirKLAsmScore prior (schedParams S h) hJ hNv s h score k kn kv Ec kl σ)ᶜ) ∩ RetAll) ≤
      ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta) := by
  have ha := S.prec_pos h
  refine (measure_mono (dirKLGood_scoreFailure_subset prior hJ hNv s h score k kn kv Ec kl ha
    RetAll)).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact dirApproxV3KL_firstScoreFailure_le_sched S (dirKLAsmThresholds (schedParams S h) k kn kv Ec) hEc
      (by simp only [dirKLAsmThresholds, hkc]; exact le_rfl)
      (by simp only [dirKLAsmThresholds, hknc]; exact le_rfl)
      (by simp only [dirKLAsmThresholds, hkvc]; exact le_rfl) prior (Oracle.normalizedField score)
      (Oracle.measurable_normalizedField hscore) (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h)
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
      (dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll)
      (dirKLAsmEvalQuery (schedParams S h) hJ hNv s h score)
      (fun e => measurable_dirKLAsmEvalQuery hJ hNv s h score hscore e) umax εsc hass hu hCd hdom
  · rw [hη]
    exact dirKL_medianFail_le S hh hupper μ prior score s L c Cn traceBudget Bδ εsc ϑ hL hc0 hCn hT hB hϑ hscore barX
      hb hyp RetAll hRet


/-- **The forward KL retention event, as a set of histories**: the retention of all signed queries of all replicas at the `J + 2` quadrature nodes
(`Tests.klRetentionAll`), evaluated at the starting point and the array of the history. -/
def dirKLGoodRetKL (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  {q | (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j) ∈
    Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
      (fun z => dirApproxV3Cache score s z) barX}

/-- **The discarded mass of the forward KL retention event** (`Oracle.estimate_query_exception_mass`, through `Tests.klCommonRetention_exception_mass`
and the law of the arrays): `(μ ⊗ ν)((dirKLGoodRetKL)ᶜ) ≤ J_cov (J + 2) · 2 · μ(univ) e^{-L/(2c)}`, under the pre-draw smallness `hyp.small` of `KLScoreHyp`. -/
theorem dirKLGood_retKL_compl_le (S : DirApproxSchedData) {h : ℝ}
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (L c Cn traceBudget Bδ εsc : ℝ) (hL : 0 < L) (hc0 : 0 < c)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLGoodRetKL S h prior score s barX)ᶜ ≤
      ((S.J * ((S.J + 2) * 2) : ℕ) : ℝ≥0∞) * (μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) := by
  have hcm : Measurable (fun z : EuclideanSpace ℝ ι => dirApproxV3Cache score s z) :=
    dirApproxV3Measurable_cache score hscore s measurable_id
  have hGm : Measurable (fun f : DirApproxV3KLFlat (schedParams S h) ι => fun i j => (dirApproxV3KLToSeeds f).gauss i j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      dirApproxV3KL_measurable_gauss (schedParams S h) (F := fun f : DirApproxV3KLFlat (schedParams S h) ι => f) measurable_id i j
  have hfm : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι =>
      (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j)) := measurable_fst.prodMk (hGm.comp measurable_snd)
  have hmap : (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)).map (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι =>
      (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j)) = μ.prod (Tests.klArrayLaw (ι := ι) S.J S.J) := by
    have := Measure.map_prod_map μ (dirApproxV3KLSeedLaw (schedParams S h) ι) (f := fun z : EuclideanSpace ℝ ι => z)
      (g := fun f : DirApproxV3KLFlat (schedParams S h) ι => fun i j => (dirApproxV3KLToSeeds f).gauss i j) measurable_id hGm
    rw [show (Measure.map (fun z : EuclideanSpace ℝ ι => z) μ) = μ from Measure.map_id,
      dirKL_seedLaw_map_gauss (schedParams S h) ι] at this
    exact this.symm
  have hdmeas : ∀ k : Fin S.J × Fin (S.J + 2) × Bool, Measurable (Tests.klSignedDir (ι := ι) S.J S.J k) :=
    fun k => (Tests.measurePreserving_klSignedDir S.J S.J k).measurable
  have hR : MeasurableSet (Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
      (fun z => dirApproxV3Cache score s z) barX) :=
    Tests.measurableSet_klCommonRetention prior s
      (fun k : Fin S.J × Fin (S.J + 2) × Bool => Tests.approxKLScale (Real.exp (3 * h)) S.J k.2.1)
      (fun k => Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J k.2.1) (fun z => z)
      (fun z => dirApproxV3Cache score s z) (fun k => barX k.2.1) (Tests.klSignedDir S.J S.J)
      measurable_id hcm (fun k => hb k.2.1) hdmeas
  have hexc := Tests.klCommonRetention_exception_mass μ (Tests.klArrayLaw (ι := ι) S.J S.J) prior s
    (fun k : Fin S.J × Fin (S.J + 2) × Bool => Tests.approxKLScale (Real.exp (3 * h)) S.J k.2.1)
    (fun k => Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J k.2.1) L c hL hc0 (fun z => z)
    (fun z => dirApproxV3Cache score s z) (fun k => barX k.2.1) (Tests.klSignedDir S.J S.J)
    (Tests.measurePreserving_klSignedDir S.J S.J) measurable_id hcm (fun k => hb k.2.1) (fun k => hyp.small k.2.1)
  have hcard : (Fintype.card (Fin S.J × Fin (S.J + 2) × Bool)) = S.J * ((S.J + 2) * 2) := by simp
  rw [hcard] at hexc
  have hpre : (dirKLGoodRetKL S h prior score s barX)ᶜ =
      (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι =>
        (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j)) ⁻¹'
        (Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
          (fun z => dirApproxV3Cache score s z) barX)ᶜ := rfl
  have hm := Measure.map_apply (μ := μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) hfm hR.compl
  rw [hmap] at hm
  rw [hpre]
  exact hm.symm.le.trans hexc

/-- **The probability of the bad event `Goodᶜ ∩ Acc` of the v3 KL assembly** (`dirKLAsmGood`: every reached slot satisfies its side conditions and is not a false decision;
`Acc`: every decision of the program is `true`, the setting of every per-history statement).  Assume the deterministic inclusions `I`
(`dirKLGoodIncl_of_chain`).  Then

`(μ ⊗ ν)(Goodᶜ ∩ Acc) ≤ e^{-p}`                                           (the starting localization: `dirKLGood_startLoc_failure_le`)
`  + μ(univ)(∑ stage + node + validation budgets + exp(-9J_cov/32))`        (the false acceptances: `dirKLGood_deliv_le`)
`  + (256 C₀⁴ C_dom/(c_cov² c_a)) 𝔏₂⁹ h̄ ε_sc²/η + J_cov(288 C'(1+B_δ)𝔏₂²/(c_a ϑ²)) h̄ ε_sc²/η`   (the score failures on `RetAll`: `dirKLGood_firstScoreFailure`)
`  + (μ ⊗ ν)(RetAllᶜ)`                                                      (the density-ratio exceptional probability of `lem:gaussian-query`).

The only localization and anchor accuracy failures are therefore the starting localization and the events already carrying budgets; the remaining
unbounded event is `RetAllᶜ` and the new hypothesis is `hdomW`, the domination of the evaluations on `dirKLGoodRetE` (the retained event with the localization
without the forward KL part at the last Euler slot), which replaces `hdom` of `DirApproxV3KLFailInputs`. -/
theorem dirKL_probGood_compl_le (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)
    (I : DirKLGoodIncl prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)
    (hmu : μ ≤ Channel.outputLaw prior s) {δ dstar p : ℝ} (hδ : 0 < δ) (hu0 : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar) (hp : 0 ≤ p)
    (hcs : k.cs = 1 / 32) (hKs : k.Ks = 16 * (dstar + p))
    (hGs : DirKLMomGuards (schedParams S h) k k.cs k.Ks) (hGf : DirKLMomGuards (schedParams S h) k k.cf k.Kf)
    (hGn : DirKLNodeGuards (schedParams S h) kn) (hGv : DirKLNodeGuards (schedParams S h) kv)
    (hkl : DirKLKLGuards S h kl)
    (hkc : k.cCov = S.X.cCov) (hknc : kn.cCov = S.X.cCov) (hkvc : kv.cCov = S.X.cCov)
    (hEc : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ Ec)
    (RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι))
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e ≤ umax)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdomW : ∀ e : DirApproxV3KLEval (schedParams S h),
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll e)
        (dirKLAsmEvalQuery (schedParams S h) hJ hNv s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e))
    (L c Cn traceBudget Bδ ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (hϑ : 0 < ϑ) (hη : kl.η = ϑ / S.L2)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    (hRet : ∀ q ∈ RetAll, (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j) ∈
      Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
        (fun z => dirApproxV3Cache score s z) barX) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((dirKLAsmGood prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)ᶜ ∩
          dirKLAcc (schedParams S h) hJ s h score) ≤
      ENNReal.ofReal (Real.exp (-p)) +
      μ univ * (∑ σ, dirKLStageBudget (schedParams S h) k σ + dirKLNodeBudgetSum (schedParams S h) kn +
        dirKLValBudgetSum (schedParams S h) kv +
        ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) +
      (ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta)) +
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) RetAllᶜ := by
  have hsub := I.compl_subset
  have hA := dirKLGood_startLoc_failure_le prior hJ s h score k kl μ hmu hδ hu0 hd hp hcs hKs
  have hB' := dirKLGood_deliv_le prior hJ hNv s h score k kn kv Ec kl hGs hGf hGn hGv hscore hh hupper hkl.hκ hkl.hK0
    hkl.h3κ S.sched.common.J_pos (S.prec_pos h) hkl.hc0 hkl.hD hkl.hrate hkl.hK0' hkl.hL hkl.hLD hkl.hδ hkl.hB μ
  have hC := dirKLGood_firstScoreFailure S hh hupper hJ hNv μ prior score hscore s k kn kv Ec kl hkc hknc hkvc hEc
    RetAll umax εsc hass hu hCd hdomW L c Cn traceBudget Bδ ϑ hL hc0 hCn hT hB hϑ hη barX hb hyp hRet
  have hCsub : dirKLGoodScoreBucket prior (schedParams S h) hJ hNv s h score k kn kv Ec kl ⊆
      (dirKLGoodScoreBucket prior (schedParams S h) hJ hNv s h score k kn kv Ec kl ∩ RetAll) ∪ RetAllᶜ := by
    intro q hq
    by_cases hr : q ∈ RetAll
    · exact Or.inl ⟨hq, hr⟩
    · exact Or.inr hr
  have hC' : (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
      (dirKLGoodScoreBucket prior (schedParams S h) hJ hNv s h score k kn kv Ec kl) ≤ _ :=
    (measure_mono hCsub).trans ((measure_union_le _ _).trans (add_le_add hC le_rfl))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add ((measure_union_le _ _).trans (add_le_add hA hB')) hC' |>.trans_eq ?_
  ring

/-- **The bound with the retention complement split**: `RetAllᶜ ⊆ (dirKLGoodRetKL)ᶜ ∪ (dirKLGoodRetKL ∩ RetAllᶜ)` because `hRet : RetAll ⊆ dirKLGoodRetKL`.  The first part has the
derived bound `dirKLGood_retKL_compl_le`; the second is the part of the density-ratio exceptional event that belongs to the evaluations of the program (cache, probes,
nodes, validation), kept as the hypothesis `hEval` (its supplier would be `Oracle.estimate_query_exception_mass` for each evaluation, which needs the pre-draw smallness
of the likelihood shift on the retained event; see the documentation). -/
theorem dirKL_probGood_compl_le_split (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)
    (I : DirKLGoodIncl prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)
    (hmu : μ ≤ Channel.outputLaw prior s) {δ dstar p : ℝ} (hδ : 0 < δ) (hu0 : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar) (hp : 0 ≤ p)
    (hcs : k.cs = 1 / 32) (hKs : k.Ks = 16 * (dstar + p))
    (hGs : DirKLMomGuards (schedParams S h) k k.cs k.Ks) (hGf : DirKLMomGuards (schedParams S h) k k.cf k.Kf)
    (hGn : DirKLNodeGuards (schedParams S h) kn) (hGv : DirKLNodeGuards (schedParams S h) kv)
    (hkl : DirKLKLGuards S h kl)
    (hkc : k.cCov = S.X.cCov) (hknc : kn.cCov = S.X.cCov) (hkvc : kv.cCov = S.X.cCov)
    (hEc : S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ Ec)
    (RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι))
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e ≤ umax)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdomW : ∀ e : DirApproxV3KLEval (schedParams S h),
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLGoodRetE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll e)
        (dirKLAsmEvalQuery (schedParams S h) hJ hNv s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime (schedParams S h).a (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h) e))
    (L c Cn traceBudget Bδ ϑ : ℝ) (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (hϑ : 0 < ϑ) (hη : kl.η = ϑ / S.L2)
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    (hRet : ∀ q ∈ RetAll, (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j) ∈
      Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
        (fun z => dirApproxV3Cache score s z) barX)
    {δEval : ℝ≥0∞}
    (hEval : (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
      (dirKLGoodRetKL S h prior score s barX ∩ RetAllᶜ) ≤ δEval) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        ((dirKLAsmGood prior (schedParams S h) hJ hNv s h score k kn kv Ec kl)ᶜ ∩
          dirKLAcc (schedParams S h) hJ s h score) ≤
      ENNReal.ofReal (Real.exp (-p)) +
      μ univ * (∑ σ, dirKLStageBudget (schedParams S h) k σ + dirKLNodeBudgetSum (schedParams S h) kn +
        dirKLValBudgetSum (schedParams S h) kv +
        ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) +
      (ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta)) +
      (((S.J * ((S.J + 2) * 2) : ℕ) : ℝ≥0∞) * (μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) + δEval) := by
  refine (dirKL_probGood_compl_le S hh hupper hJ hNv μ prior score hscore s k kn kv Ec kl I hmu hδ hu0 hd hp hcs hKs hGs hGf
    hGn hGv hkl hkc hknc hkvc hEc RetAll umax εsc hass hu hCd hdomW L c Cn traceBudget Bδ ϑ hL hc0 hCn hT hB hϑ hη barX hb
    hyp hRet).trans ?_
  gcongr
  have hsub : RetAllᶜ ⊆ (dirKLGoodRetKL S h prior score s barX)ᶜ ∪ (dirKLGoodRetKL S h prior score s barX ∩ RetAllᶜ) := by
    intro q hq
    by_cases hr : q ∈ dirKLGoodRetKL S h prior score s barX
    · exact Or.inr ⟨hr, hq⟩
    · exact Or.inl hr
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (dirKLGood_retKL_compl_le S μ prior score hscore s L c Cn traceBudget Bδ εsc hL hc0 barX hb hyp) hEval))

/-- The evaluations of the slots other than the last Euler slot have the same retained event with `dirKLGoodLoc` and with `dirKLAsmLoc`. -/
theorem dirKLGood_retE_eq_of_ne {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
    {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
    {kl : DirKLKLParams} (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)) (e : DirApproxV3KLEval P)
    (he : e.1 ≠ .eulerCov (Fin.last P.J)) :
    dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e =
      dirKLAsmRetainedE prior P hJ hNv s h score k kn kv Ec kl RetAll e := by
  unfold dirKLGoodRetE dirKLAsmRetainedE
  have hl : dirKLGoodLoc prior P hJ s h score k kl e.1 = dirKLAsmLoc prior P hJ s h score k kl e.1 := by
    cases hσ : e.1 with
    | eulerCov l =>
      have hne : l ≠ Fin.last P.J := fun hl' => he (by rw [hσ, hl'])
      ext q
      simp [dirKLGoodLoc, dirKLAsmLoc, hne]
    | cache => rfl
    | startCov => rfl
    | node _ _ _ => rfl
    | auxCov _ _ => rfl
    | validation _ _ => rfl
  rw [hl]

/-- **`hdomW` from `hdom`**: the domination of the evaluations of every slot other than the last Euler slot on `dirKLGoodRetE` is the domination `hdom` on
`dirKLAsmRetainedE`; only the evaluations of the last Euler slot need the new hypothesis. -/
theorem dirKLGood_hdomW_of_hdom {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
    {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
    {kl : DirKLKLParams} (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (μ : Measure (EuclideanSpace ℝ ι)) (RetAll : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)) {Cd : ℝ}
    (hdom : ∀ e : DirApproxV3KLEval P,
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw P ι))
        (dirKLAsmRetainedE prior P hJ hNv s h score k kn kv Ec kl RetAll e)
        (dirKLAsmEvalQuery P hJ hNv s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e))
    (hlast : ∀ e : DirApproxV3KLEval P, e.1 = .eulerCov (Fin.last P.J) →
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw P ι))
        (dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e)
        (dirKLAsmEvalQuery P hJ hNv s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e)) :
    ∀ e : DirApproxV3KLEval P,
      Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw P ι))
        (dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e)
        (dirKLAsmEvalQuery P hJ hNv s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e) := by
  intro e
  by_cases he : e.1 = .eulerCov (Fin.last P.J)
  · exact hlast e he
  · rw [dirKLGood_retE_eq_of_ne prior RetAll e he]
    exact hdom e

end Schedule

end SqrtDiffusion.Algorithm.DirectApprox
