import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmProgram
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFailMain
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompSched

/-!
# End-to-end assembly (v3, forward KL), item (ii): the first exception is a prescribed score error failure

`docs/implementation/T5-v3-assembly.md`, Section 1 (ii).  Retarget of `DirApproxAsmFail.lean`.

* `dirKLProbeQuery`, `dirKLAsmEvalQuery`: the query point of every score evaluation `e : DirApproxV3KLEval P` at a history `q` (the cache at
  `z`; the antithetic probes `x^est_{i,±} = estimateQuery a x anchor (±G_i)`; the node and validation estimates); `measurable_dirKLAsmEvalQuery`;
* `dirKL_probe_fail_exists`, `dirKL_est_fail`: a violated returned-error bound is a violated prescribed bound of an evaluation;
* `dirKLAsmRetainedE`: `Retained σ ∩ Loc σ ∩ Anc σ ∩ RetAll` (the event `𝒢_u`; `RetAll` collects the density-ratio retention events of
  `lem:gaussian-query`, an abstract measurable event: the domination `hdom` holds on it only);
* `dirKL_scoreFailure_subset`: the first score failure (retained, localization and anchor accuracy holding, `RetAll`) lies in the union of the
  failures of the prescribed bounds of the evaluations and the median score error of the forward KL statistic;
* `dirKL_medianFailure_le`: the mass of the median score error on the retention event, from `klStatisticError_subset` and the replica first
  failure (`lem:forward-kl-score`), through the law of the arrays `dirKL_seedLaw_map_gauss`;
* `dirKLAsm_firstScoreFailure`: the weighted bound of (ii) at the schedule.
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

section Queries

variable {ι : Type u} [Fintype ι]

/-- The query point with index `i < 2 J_cov` of a second moment stage: `x^est_{i,+}` for `i < J_cov`, `x^est_{i - J_cov, -}` otherwise. -/
def dirKLProbeQuery {Jc : ℕ} (a : ℝ) (x anchor : EuclideanSpace ℝ ι) (G : Fin Jc → EuclideanSpace ℝ ι)
    (i : Fin (2 * Jc)) : EuclideanSpace ℝ ι :=
  Oracle.estimateQuery a x anchor
    (if h : i.val < Jc then G ⟨i.val, h⟩ else -G ⟨i.val - Jc, by omega⟩)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **A violated returned-error bound of the antithetic probes is a violated prescribed bound of one evaluation.** -/
theorem dirKL_probe_fail_exists {Jc : ℕ} (u a cCov L : ℝ) (ha : 0 < a) (x anchor : EuclideanSpace ℝ ι)
    (G : Fin Jc → EuclideanSpace ℝ ι)
    (hn : ¬ Tests.covarianceReturnedErrorBoundsA prior field u a cCov L x anchor Jc G) :
    ∃ i : Fin (2 * Jc), cCov * Real.sqrt a * L <
      ‖Tests.meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a))
        (dirKLProbeQuery a x anchor G i)‖ := by
  by_contra hall
  push Not at hall
  apply hn
  intro i
  have h1 := hall ⟨i.val, by have := i.2; omega⟩
  have h2 := hall ⟨Jc + i.val, by have := i.2; omega⟩
  have e1 : dirKLProbeQuery a x anchor G ⟨i.val, by have := i.2; omega⟩ = Oracle.estimateQuery a x anchor (G i) := by
    unfold dirKLProbeQuery
    simp [i.2]
  have e2 : dirKLProbeQuery a x anchor G ⟨Jc + i.val, by have := i.2; omega⟩ =
      Oracle.estimateQuery a x anchor (-G i) := by
    unfold dirKLProbeQuery
    have hnl : ¬ (Jc + i.val < Jc) := by omega
    have hfin : (⟨Jc + i.val - Jc, by omega⟩ : Fin Jc) = i := Fin.ext (by simp)
    simp only [hnl, dite_false, hfin]
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨probe_returnedError_le prior field u a _ ha x anchor (G i) h1,
    probe_returnedError_le prior field u a _ ha x anchor (-G i) h2⟩

/-- **The same for a node or validation estimate**: a violated returned-error bound is a violated prescribed bound at the query point. -/
theorem dirKL_est_fail (u a θ : ℝ) (ha : 0 < a) (x anchor g : EuclideanSpace ℝ ι)
    (hn : ¬ ‖Tests.covarianceProbeEstimate field u a x anchor g -
      Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor g‖ ≤ θ) :
    θ < ‖Tests.meanHistoryScoreError prior field (u + Real.log (Oracle.queryScale a))
      (Oracle.estimateQuery a x anchor g)‖ := by
  by_contra hc
  exact hn (probe_returnedError_le prior field u a θ ha x anchor g (not_lt.1 hc))

section MeasQueries

variable {Ω' : Type*} [MeasurableSpace Ω'] {field}

theorem measurable_dirKLProbeQuery {Jc : ℕ} (a : ℝ) {x anchor : Ω' → EuclideanSpace ℝ ι}
    {G : Ω' → Fin Jc → EuclideanSpace ℝ ι} (hx : Measurable x) (hβ : Measurable anchor) (hG : Measurable G)
    (i : Fin (2 * Jc)) : Measurable (fun q => dirKLProbeQuery a (x q) (anchor q) (G q) i) := by
  unfold dirKLProbeQuery
  by_cases hi : i.val < Jc
  · simp only [hi, dite_true]
    have hsel : Measurable (fun q => G q ⟨i.val, hi⟩) := (measurable_pi_apply _).comp hG
    unfold Oracle.estimateQuery
    fun_prop
  · simp only [hi, dite_false]
    have hsel : Measurable (fun q => G q ⟨i.val - Jc, by omega⟩) := (measurable_pi_apply _).comp hG
    unfold Oracle.estimateQuery
    have := hsel.neg
    fun_prop

end MeasQueries

end Queries

section Program

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- **The query point of the evaluation `e`** at the history `q` (the program's actual query: the nominal point of the slot, perturbed by
the slot's own draw). -/
def dirKLAsmEvalQuery : DirApproxV3KLEval P → Ω → EuclideanSpace ℝ ι
  | ⟨.cache, _⟩, q => q.1
  | ⟨.startCov, i⟩, q => dirKLProbeQuery P.a q.1 (dirApproxV3Cache score s q.1) (q.2 .startCov) i
  | ⟨.eulerCov l, i⟩, q => dirKLProbeQuery P.a (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) (q.2 (.eulerCov l)) i
  | ⟨.node kk i j, _⟩, q => Oracle.estimateQuery P.a
      (dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j)
      (dirKLNodeAnchor P hJ s h score q.1 i j) (q.2 (.node kk i j))
  | ⟨.auxCov kk p, i⟩, q => dirKLProbeQuery P.a
      (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) (q.2 (.auxCov kk p)) i
  | ⟨.validation i j, _⟩, q => Oracle.estimateQuery P.a
      (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)
      (dirKLValAnchor P hNv s h score q.1 i j) (q.2 (.validation i j))

/-- **The prescribed thresholds** of the evaluations: the cache `E_c`, the probes `c_cov √a L`, the node and validation estimates. -/
def dirKLAsmThresholds : DirApproxV3KLThresholds :=
  ⟨Ec, k.cCov * Real.sqrt P.a * P.L, kn.cCov * Real.sqrt P.a * P.L, kv.cCov * Real.sqrt P.a * P.L⟩

/-- **The retained event of the evaluation `e`** (`𝒢_u`): the slot is reached with no earlier exception, its localization and anchor accuracy
conditions hold, and the density-ratio retention `RetAll` holds.  It does not contain the prescribed bound at the query point of `e`. -/
def dirKLAsmRetainedE (RetAll : Set Ω) (e : DirApproxV3KLEval P) : Set Ω :=
  dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl e.1 ∩ dirKLAsmLoc prior P hJ s h score k kl e.1 ∩
    dirKLAsmAnc prior P hJ hNv s h score k kn kv e.1 ∩ RetAll

variable {P}

/-- **The query points of the evaluations are measurable.** -/
theorem measurable_dirKLAsmEvalQuery (hscore : Measurable (Function.uncurry score)) (e : DirApproxV3KLEval P) :
    Measurable (dirKLAsmEvalQuery P hJ hNv s h score e) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  obtain ⟨σ, v⟩ := e
  cases σ with
  | cache => exact measurable_fst
  | startCov =>
    exact measurable_dirKLProbeQuery P.a (x := fun q : Ω => q.1) measurable_fst hc
      ((measurable_pi_apply (.startCov : DirApproxV3KLSlot P)).comp measurable_snd) v
  | eulerCov l =>
    exact measurable_dirKLProbeQuery P.a (dirKL_measurable_eulerPoint P s h score hscore l.succ)
      (by
        unfold dirApproxV3KLCenter dirApproxV3KLScale
        exact hc.const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J (l.succ : ℕ)))
      ((measurable_pi_apply (.eulerCov l : DirApproxV3KLSlot P)).comp measurable_snd) v
  | node kk i j =>
    unfold dirKLAsmEvalQuery Oracle.estimateQuery
    have hx := dirKL_measurable_nodeNominal P hJ s h score hscore kk i j
    have hβ := dirKL_measurable_nodeAnchor P hJ s h score hscore i j
    have hg : Measurable (fun q : Ω => q.2 (.node kk i j)) :=
      (measurable_pi_apply (.node kk i j : DirApproxV3KLSlot P)).comp measurable_snd
    fun_prop
  | auxCov kk p =>
    exact measurable_dirKLProbeQuery P.a (dirKL_measurable_auxPoint P hJ s h score hscore kk p)
      (by
        unfold dirApproxV3LookAheadCenter
        exact hc.const_smul (Real.exp (3 * h)))
      ((measurable_pi_apply (.auxCov kk p : DirApproxV3KLSlot P)).comp measurable_snd) v
  | validation i j =>
    unfold dirKLAsmEvalQuery Oracle.estimateQuery
    have hx := dirKL_measurable_valNominal P hJ hNv s h score hscore i j
    have hβ := dirKL_measurable_valAnchor P hNv s h score hscore i j
    have hg : Measurable (fun q : Ω => q.2 (.validation i j)) :=
      (measurable_pi_apply (.validation i j : DirApproxV3KLSlot P)).comp measurable_snd
    fun_prop


/-- **The median score error of the forward KL statistic** (the event `η < |Ŝ_KL - S_KL|`). -/
def dirKLMedianFail (η : ℝ) : Set Ω :=
  {q | η < |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
        (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
      Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
        (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss|}

/-- **The first score failure lies in the failures of the prescribed bounds of the evaluations and the median score error.**  At a retained
history (reached, no earlier exception) with the localization and the anchor accuracy of the slot and the retention `RetAll`, a violated
score condition at a slot is a violated prescribed bound of one of its evaluations (cache `E_c`, probes `c_cov√a L`, node and validation
estimates), or, at the last Euler slot, the median score error of the forward KL statistic. -/
theorem dirKL_scoreFailure_subset (ha : 0 < P.a) (RetAll : Set Ω) :
    ((⋃ σ, dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ ∩ dirKLAsmLoc prior P hJ s h score k kl σ ∩
        dirKLAsmAnc prior P hJ hNv s h score k kn kv σ ∩
        (dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ)ᶜ) ∩ RetAll) ⊆
      (⋃ e : DirApproxV3KLEval P, dirKLAsmRetainedE prior P hJ hNv s h score k kn kv Ec kl RetAll e ∩
        {q | dirApproxV3KLEvalThreshold P (dirKLAsmThresholds P k kn kv Ec) e <
          ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
            (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e)
            (dirKLAsmEvalQuery P hJ hNv s h score e q)‖}) ∪
      (dirKLMedianFail (P := P) prior s h score kl.η ∩ RetAll) := by
  rintro q ⟨hq, hret⟩
  obtain ⟨σ, ⟨⟨⟨hr, hl⟩, hanc⟩, hs⟩⟩ := mem_iUnion.mp hq
  have hmem : ∀ e : DirApproxV3KLEval P, e.1 = σ → q ∈ dirKLAsmRetainedE prior P hJ hNv s h score k kn kv Ec kl RetAll e := by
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

end Program


section Schedule

open DirApproxSchedData

variable {ι : Type u} [Fintype ι]

/-- **The median score error on the retention event** (`lem:forward-kl-score`, through the law of the arrays).  On the product space
`μ ⊗ ν` of the program, the median score error `ϑ/𝔏₂ < |Ŝ_KL - S_KL|` on the retention event has mass at most the first-failure bound of the
replicas: `klStatisticError_subset` and `dirApproxV3KL_replica_firstFailure_le_sched` after the map `(z, f) ↦ (z, G(f))`, which sends
`μ ⊗ ν` to `μ ⊗ klArrayLaw` (`dirKL_seedLaw_map_gauss`). -/
theorem dirKL_medianFail_le (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s L c Cn traceBudget Bδ εsc ϑ : ℝ)
    (hL : 0 < L) (hc0 : 0 < c) (hCn : 0 ≤ Cn) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ) (hϑ : 0 < ϑ)
    (hscore : Measurable (Function.uncurry score))
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : ∀ j, Measurable (barX j))
    (hyp : Tests.KLScoreHyp prior (Oracle.normalizedField score) μ s (Real.exp (3 * h)) (S.prec h) L c Cn traceBudget
      Bδ εsc S.J (fun z => z) (fun z => dirApproxV3Cache score s z) barX)
    (RetKL : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι))
    (hRet : ∀ q ∈ RetKL, (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j) ∈
      Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
        (fun z => dirApproxV3Cache score s z) barX) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
        (dirKLMedianFail (P := schedParams S h) prior s h score (ϑ / S.L2) ∩ RetKL) ≤
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta) := by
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
  have hsub : (dirKLMedianFail (P := schedParams S h) prior s h score (ϑ / S.L2) ∩ RetKL) ⊆
      (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι =>
        (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j)) ⁻¹'
        ({p | ∃ i, ϑ / S.L2 <
            |Tests.klReplicaErrorAt prior (Oracle.normalizedField score) s (Real.exp (3 * h)) (S.prec h) S.J S.J
              (fun z => z) (fun z => dirApproxV3Cache score s z) i p|} ∩
          Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
            (fun z => dirApproxV3Cache score s z) barX) := by
    intro q hq
    refine ⟨?_, hRet q hq.2⟩
    exact Tests.klStatisticError_subset prior (Oracle.normalizedField score) s (Real.exp (3 * h)) (S.prec h) ϑ S.L2
      S.J S.J S.sched.common.J_pos (fun z => z) (fun z => dirApproxV3Cache score s z) hq.1
  refine (measure_mono hsub).trans ?_
  refine (Measure.le_map_apply hfm.aemeasurable _).trans ?_
  rw [hmap]
  refine (Measure.le_restrict_apply _ _).trans ?_
  exact dirApproxV3KL_replica_firstFailure_le_sched S hh hupper μ prior (Oracle.normalizedField score) s L c Cn
    traceBudget Bδ εsc ϑ hL hc0 hCn hT hB hϑ (fun z => z) (fun z => dirApproxV3Cache score s z) barX
    measurable_id hcm hb hyp

/-- **Item (ii) of `prop:predictor-certificate` for the coarse step of the forward KL program under `eq:schedule`** (weighted first
prescribed-score failure).  On the retention event `RetAll`, the histories at which the first exception is a failure of the prescribed
score errors (a retained slot whose localization and anchor accuracy hold but whose score condition fails) have mass at most

`(256 C₀⁴ C_dom/(c_cov² c_a)) 𝔏₂⁹ h̄ ε_sc²/η` (the evaluations: cache, probes, nodes, validation estimates)
`+ J_cov (288 C_dom'(1+B_δ) 𝔏₂²/(c_a ϑ²)) h̄ ε_sc²/η` (the median score error of the forward KL statistic: the replica term).

Hypotheses (none derived here): the score error assumption `hass` at the query times (`hu`), the domination `hdom` of the restricted query law of
every evaluation on `retainedE e` (tag (b); for the cache it is `μ ≤ q_s`, `cache_domination`), the pre-draw hypotheses `hyp` of
`lem:forward-kl-score`, and the retention events (`RetAll`, whose complement is the density-ratio exceptional probability, a T8 input). -/
theorem dirKLAsm_firstScoreFailure (S : DirApproxSchedData) {h : ℝ} (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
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
        (dirKLAsmRetainedE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll e)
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
            dirKLAsmLoc prior (schedParams S h) hJ s h score k kl σ ∩
            dirKLAsmAnc prior (schedParams S h) hJ hNv s h score k kn kv σ ∩
            (dirKLAsmScore prior (schedParams S h) hJ hNv s h score k kn kv Ec kl σ)ᶜ) ∩ RetAll) ≤
      ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) +
      ENNReal.ofReal (((S.J : ℝ) * (288 * (Cn * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (S.L2 ^ 2 / (S.c.ca * ϑ ^ 2)))) * S.sched.barH h * εsc ^ 2 / S.eta) := by
  have ha := S.prec_pos h
  refine (measure_mono (dirKL_scoreFailure_subset prior hJ hNv s h score k kn kv Ec kl ha
    RetAll)).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact dirApproxV3KL_firstScoreFailure_le_sched S (dirKLAsmThresholds (schedParams S h) k kn kv Ec) hEc
      (by simp only [dirKLAsmThresholds, hkc]; exact le_rfl)
      (by simp only [dirKLAsmThresholds, hknc]; exact le_rfl)
      (by simp only [dirKLAsmThresholds, hkvc]; exact le_rfl) prior (Oracle.normalizedField score)
      (Oracle.measurable_normalizedField hscore) (dirApproxV3KLSlotTime (schedParams S h) hJ hNv s h)
      (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι))
      (dirKLAsmRetainedE prior (schedParams S h) hJ hNv s h score k kn kv Ec kl RetAll)
      (dirKLAsmEvalQuery (schedParams S h) hJ hNv s h score)
      (fun e => measurable_dirKLAsmEvalQuery hJ hNv s h score hscore e) umax εsc hass hu hCd hdom
  · rw [hη]
    exact dirKL_medianFail_le S hh hupper μ prior score s L c Cn traceBudget Bδ εsc ϑ hL hc0 hCn hT hB hϑ hscore barX
      hb hyp RetAll hRet

end Schedule

end SqrtDiffusion.Algorithm.DirectApprox
