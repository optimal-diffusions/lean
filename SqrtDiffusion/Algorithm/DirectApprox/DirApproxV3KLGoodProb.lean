import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodMaster

/-!
# The good event of the v3 KL assembly: the probability bound of `Goodᶜ ∩ Acc`

`docs/implementation/T5-v3-good-event.md`.  The three bounds that, with the decomposition `dirKLGood_compl_subset`, bound the probability of the bad event:

* `dirKLGood_startLoc_failure_le`: the starting localization fails with probability at most `e^{-p}` (`nominalMoment_source_bad_measure_le`);
* `dirKLGood_deliv_le`: the delivered false acceptance events have total probability at most `μ(univ)(∑ stage budgets + node budgets + validation budgets + exp(-9 J_cov/32))`;
* `dirKLGood_scoreFailure_subset`, `dirKLGood_firstScoreFailure`: the score failures with the localization without the forward KL part, on the retention event
  `RetAll`; this needs the domination hypothesis `hdomW` on `dirKLGoodRetE` (the strong `Loc` of `dirKLAsmRetainedE` is replaced by `dirKLGoodLoc` only at the last Euler slot);
* `dirKL_probGood_compl_le`: the sum of the three and of the probability of `RetAllᶜ`.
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

section Program

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

variable {P}

/-- **The first score failure lies in the failures of the prescribed bounds of the evaluations and the median score error.**  At a retained
history (reached, no earlier exception) with the localization and the anchor accuracy of the slot and the retention `RetAll`, a violated
score condition at a slot is a violated prescribed bound of one of its evaluations (cache `E_c`, probes `c_cov√a L`, node and validation
estimates), or, at the last Euler slot, the median score error of the forward KL statistic. -/
theorem dirKLGood_scoreFailure_subset (ha : 0 < P.a) (RetAll : Set Ω) :
    ((⋃ σ, dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ ∩ dirKLGoodLoc prior P hJ s h score k kl σ ∩
        dirKLAsmAnc prior P hJ hNv s h score k kn kv σ ∩
        (dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ)ᶜ) ∩ RetAll) ⊆
      (⋃ e : DirApproxV3KLEval P, dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e ∩
        {q | dirApproxV3KLEvalThreshold P (dirKLAsmThresholds P k kn kv Ec) e <
          ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
            (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e)
            (dirKLAsmEvalQuery P hJ hNv s h score e q)‖}) ∪
      (dirKLMedianFail (P := P) prior s h score kl.η ∩ RetAll) := by
  rintro q ⟨hq, hret⟩
  obtain ⟨σ, ⟨⟨⟨hr, hl⟩, hanc⟩, hs⟩⟩ := mem_iUnion.mp hq
  have hmem : ∀ e : DirApproxV3KLEval P, e.1 = σ → q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e := by
    intro e he
    subst he
    exact ⟨⟨⟨hr, hl⟩, hanc⟩, hret⟩
  have hb := Oracle.queryScale_pos ha
  cases σ with
  | cache =>
    left
    refine mem_iUnion.mpr ⟨⟨.cache, ⟨0, by simp [dirApproxV3KLEvalCount]⟩⟩, hmem _ rfl, ?_⟩
    have hs' : Ec < ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ := not_le.1 hs
    simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery, Tests.meanHistoryScoreError, dirApproxV3Cache] using hs'
  | startCov =>
    left
    obtain ⟨i, hi⟩ := dirKL_probe_fail_exists prior (Oracle.normalizedField score) s P.a k.cCov P.L ha q.1
      (dirApproxV3Cache score s q.1) (q.2 .startCov) hs
    refine mem_iUnion.mpr ⟨⟨.startCov, i⟩, hmem _ rfl, ?_⟩
    simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery] using hi
  | eulerCov l =>
    by_cases hp : Tests.covarianceReturnedErrorBoundsA prior (Oracle.normalizedField score)
        (dirApproxV3KLTime P s h l.succ) P.a k.cCov P.L
        (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
        (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) P.Jcov (q.2 (.eulerCov l))
    · right
      refine ⟨?_, hret⟩
      by_contra hmed
      apply hs
      refine ⟨hp, fun hl' => ?_⟩
      subst hl'
      have : |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
          (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
        Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
          (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤ kl.η := not_lt.1 hmed
      exact this
    · left
      obtain ⟨i, hi⟩ := dirKL_probe_fail_exists prior (Oracle.normalizedField score)
        (dirApproxV3KLTime P s h l.succ) P.a k.cCov P.L ha _ _ (q.2 (.eulerCov l)) hp
      refine mem_iUnion.mpr ⟨⟨.eulerCov l, i⟩, hmem _ rfl, ?_⟩
      simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
        dirKLAsmEvalQuery] using hi
  | node kk i j =>
    left
    by_cases hns : i.val ≠ 0 ∧ j.val = 0
    · exact (hs (fun h' => absurd hns h')).elim
    · have hcount : 0 < dirApproxV3KLEvalCount P (.node kk i j) := by
        show 0 < (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1)
        split_ifs
        all_goals omega
      have hs' : ¬ ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a
          (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
          (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node kk i j)) -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) (coarseNode hJ s h i j) P.a
          (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
          (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node kk i j))‖ ≤ kn.cCov * Real.sqrt P.a * P.L :=
        fun hle => hs (fun _ => hle)
      have := dirKL_est_fail prior (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a _ ha _ _ _ hs'
      refine mem_iUnion.mpr ⟨⟨.node kk i j, ⟨0, hcount⟩⟩, hmem _ rfl, ?_⟩
      simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
        dirKLAsmEvalQuery] using this
  | auxCov kk p =>
    left
    obtain ⟨i, hi⟩ := dirKL_probe_fail_exists prior (Oracle.normalizedField score) (s + 3 * h) P.a k.cCov P.L ha _ _
      (q.2 (.auxCov kk p)) hs
    refine mem_iUnion.mpr ⟨⟨.auxCov kk p, i⟩, hmem _ rfl, ?_⟩
    simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery] using hi
  | validation i j =>
    left
    by_cases hns : i.val ≠ 0 ∧ j.val = 0
    · exact (hs (fun h' => absurd hns h')).elim
    · have hcount : 0 < dirApproxV3KLEvalCount P (.validation i j) := by
        show 0 < (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1)
        split_ifs
        all_goals omega
      have hs' : ¬ ‖Tests.covarianceProbeEstimate (Oracle.normalizedField score) (dirApproxValNode hNv s h i j) P.a
          (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
          (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j)) -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) (dirApproxValNode hNv s h i j) P.a
          (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
          (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j))‖ ≤ kv.cCov * Real.sqrt P.a * P.L :=
        fun hle => hs (fun _ => hle)
      have := dirKL_est_fail prior (Oracle.normalizedField score) (dirApproxValNode hNv s h i j) P.a _ ha _ _ _ hs'
      refine mem_iUnion.mpr ⟨⟨.validation i j, ⟨0, hcount⟩⟩, hmem _ rfl, ?_⟩
      simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
        dirKLAsmEvalQuery] using this


/-- **The starting localization fails with probability at most `e^{-p}`** (with the starting moment `(c_s, K_s) = (1/32, 16 (d_* + p))` of the side family and `μ ≤ q_s`). -/
theorem dirKLGood_startLoc_failure_le (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (hmu : μ ≤ Channel.outputLaw prior s)
    {δ dstar p : ℝ} (hδ : 0 < δ) (hu : s ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar) (hp : 0 ≤ p)
    (hcs : k.cs = 1 / 32) (hKs : k.Ks = 16 * (dstar + p)) :
    (μ.prod (dirApproxV3KLSeedLaw P ι)) (dirKLAsmLoc prior P hJ s h score k kl .startCov)ᶜ ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  have hsub : (dirKLAsmLoc prior P hJ s h score k kl .startCov)ᶜ ⊆
      Prod.fst ⁻¹' {x | NominalMomentBad prior s x (16 * (dstar + p))} := by
    intro q hq
    simp only [dirKLAsmLoc, mem_compl_iff, mem_ofPred_eq, hcs, hKs] at hq
    exact hq
  refine (measure_mono hsub).trans ?_
  have e : (Prod.fst ⁻¹' {x | NominalMomentBad prior s x (16 * (dstar + p))} :
      Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)) = {x | NominalMomentBad prior s x (16 * (dstar + p))} ×ˢ
        (univ : Set (DirApproxV3KLFlat P ι)) := by
    ext q; simp
  rw [e, Measure.prod_prod, measure_univ, mul_one]
  exact (Measure.le_iff'.1 hmu _).trans (nominalMoment_source_bad_measure_le prior hδ hu hd hp)

/-- **The delivered false acceptance events have total probability at most `μ(univ)(∑ budgets + exp(-9 J_cov/32))`** (the union bound of
`dirKLAsm_union_flag_le`, for the union itself). -/
theorem dirKLGood_deliv_le (hGs : DirKLMomGuards P k k.cs k.Ks) (hGf : DirKLMomGuards P k k.cf k.Kf)
    (hGn : DirKLNodeGuards P kn) (hGv : DirKLNodeGuards P kv)
    (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (h3κ : 3 * h ≤ forwardMomentsTauStar kl.κ) (hJ1 : 1 ≤ P.J)
    (hah : 0 < P.a) (hc0 : 0 < kl.c0) (hD : 1 ≤ kl.D) (hrate : 0 ≤ kl.rate) (hK0' : 1 ≤ kl.C0 * kl.D)
    (hL : 1 ≤ kl.L) (hLD : kl.L ≤ kl.D) (hδ : 0 < kl.δ)
    (hB : 8 * (Tests.approxKLReplicaBudget (Real.exp (3 * h)) P.a P.J kl.c0 kl.C0 kl.rate kl.D 2 kl.L) ^ 2 ≤ kl.δ ^ 2)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι)) (dirKLGoodDeliv prior P hJ hNv s h score k kn kv Ec kl) ≤
      μ univ * (∑ σ, dirKLStageBudget P k σ + dirKLNodeBudgetSum P kn + dirKLValBudgetSum P kv +
        ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32)))) := by
  unfold dirKLGoodDeliv
  have hKL := dirKL_klFlag_measure_le_full (prior := prior) (P := P) (κ := kl.κ) (K0 := kl.K0) (d1 := kl.d1) s h score
    hscore hh h3 hκ hK0 h3κ hJ1 kl.c0 kl.C0 kl.rate kl.D kl.L kl.η kl.δ hah hc0 hD hrate hK0' hL hLD hδ hB μ
  refine (measure_union_le _ _).trans ?_
  have h1 := dirKL_union_flag_le_slots (prior := prior) hJ s h score Ec hGs hGf hscore hh h3 μ
  have h2 := dirKL_union_nodeFlag_le prior P hJ s h score kn hGn hscore μ
  have h3'' := dirKL_union_valFlag_le prior P hJ hNv s h score kv hGv hscore μ
  have hu : (μ.prod (dirApproxV3KLSeedLaw P ι))
      ((⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩
          dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) σ) ∪
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLNodeFlag prior P hJ s h score kn σ) ∪
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLValFlag prior P hJ hNv s h score kv σ)) ≤
      μ univ * ∑ σ, dirKLStageBudget P k σ + μ univ * dirKLNodeBudgetSum P kn + μ univ * dirKLValBudgetSum P kv :=
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3''))
  calc _ ≤ _ := add_le_add hu hKL
    _ = _ := by ring

end Program

end SqrtDiffusion.Algorithm.DirectApprox
