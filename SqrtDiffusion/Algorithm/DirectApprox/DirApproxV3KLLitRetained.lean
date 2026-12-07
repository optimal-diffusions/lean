import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExcDef

/-!
# The literal predictor exception: first-failure transport (slice D)

`docs/upper/full-coverage-20261020/LITERAL-EVENT-SIGNATURES.md`, Slice D.  Manuscript: `top_down_proof.tex`, lines 1060-1085
(`prop:certificate`, `cor:first-exception`).

The literal exception is the existence of a *reached* score evaluation of the coarse step whose raw error exceeds the single uniform
threshold `θ = c_cov √a_h L_h` (the cache included), or of an individual forward KL replica whose error exceeds `c_rep/𝔏₂`.  This file
states both events at the *addresses* `e : DirApproxV3KLEval P` reached by the virtual chain (`dirKLLitAddrFail`,
`dirKLLitReplicaAddr`; no reference to the executed trace) and proves the deterministic first-failure transport:

* `dirKLAsmScore_of_evalBounds`: the score side condition of a slot follows from the bounds of its evaluations (and the median clause);
* `dirKLLit_retained_of_rawGoodBefore`: if every earlier reached evaluation has raw error at most `θ` (and, past the last Euler slot, no
  replica is off by more than `c_rep/𝔏₂`), then, outside the starting failure and the false decisions, the history is *retained* at the slot with
  its localization (without the forward KL part) and anchor accuracy: no earlier slot is a failure of the side conditions or a false decision;
* `dirKLLit_subset_union`: the literal address events lie in the starting failure, the false decisions, the complement of an arbitrary retention
  event `RetAll`, the first raw failure of the *retained* family at the class thresholds `≥ θ` (the family of
  `dirApproxV3KL_firstScoreFailure_le_sched`, instantiated at `DirApproxV3KLThresholds.uniform θ`), or the replica failure retained at the last
  Euler slot.

Nothing here is probabilistic: no independence between adaptive intervals, no normalization of restricted measures.  `c_rep` is a parameter
with `c_rep ≤ dirKLRepConst` (the Lean median tolerance is `kl.η = c_rep/𝔏₂`, `c_rep = dirKLRepConst`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

/-! ### Generic (program-level) lemmas -/

section Generic

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- The threshold of an evaluation at the uniform class thresholds is the common value. -/
theorem dirApproxV3KLEvalThreshold_uniform (θ : ℝ) (e : DirApproxV3KLEval P) :
    dirApproxV3KLEvalThreshold P (DirApproxV3KLThresholds.uniform θ) e = θ := by
  obtain ⟨σ, i⟩ := e
  cases σ <;> rfl

/-- **The score side condition of a slot from the bounds of its evaluations.**  If every evaluation of slot `σ` has score error at most
its prescribed threshold `dirKLAsmThresholds` at the query point of the history `q`, and, at the last Euler slot, the median score error of the forward KL statistic
is at most `η`, then the score side condition of the slot holds. -/
theorem dirKLAsmScore_of_evalBounds (ha : 0 < P.a) (σ : DirApproxV3KLSlot P) (q : Ω)
    (hbd : ∀ e : DirApproxV3KLEval P, e.1 = σ →
      ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
        (dirApproxV3KLEvalTime P.a (dirApproxV3KLSlotTime P hJ hNv s h) e)
        (dirKLAsmEvalQuery P hJ hNv s h score e q)‖ ≤
        dirApproxV3KLEvalThreshold P (dirKLAsmThresholds P k kn kv Ec) e)
    (hmed : σ = .eulerCov (Fin.last P.J) →
      |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
          (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
        Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
          (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤ kl.η) :
    q ∈ dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ := by
  cases σ with
  | cache =>
    have := hbd ⟨.cache, ⟨0, by simp [dirApproxV3KLEvalCount]⟩⟩ rfl
    simpa [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery, Tests.meanHistoryScoreError, dirApproxV3Cache, dirKLAsmScore] using this
  | startCov =>
    by_contra hn
    obtain ⟨i, hi⟩ := dirKL_probe_fail_exists prior (Oracle.normalizedField score) s P.a k.cCov P.L ha q.1
      (dirApproxV3Cache score s q.1) (q.2 .startCov) hn
    have := hbd ⟨.startCov, i⟩ rfl
    simp only [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery] at this
    exact absurd hi (not_lt.2 this)
  | eulerCov l =>
    have hp : Tests.covarianceReturnedErrorBoundsA prior (Oracle.normalizedField score)
        (dirApproxV3KLTime P s h l.succ) P.a k.cCov P.L
        (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
        (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) P.Jcov (q.2 (.eulerCov l)) := by
      by_contra hn
      obtain ⟨i, hi⟩ := dirKL_probe_fail_exists prior (Oracle.normalizedField score)
        (dirApproxV3KLTime P s h l.succ) P.a k.cCov P.L ha _ _ (q.2 (.eulerCov l)) hn
      have := hbd ⟨.eulerCov l, i⟩ rfl
      simp only [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
        dirKLAsmEvalQuery] at this
      exact absurd hi (not_lt.2 this)
    exact ⟨hp, fun hl => hmed (by rw [hl])⟩
  | node kk i j =>
    intro hns
    have hcount : 0 < dirApproxV3KLEvalCount P (.node kk i j) := by
      show 0 < (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1)
      split_ifs
      all_goals omega
    by_contra hn
    have := dirKL_est_fail prior (Oracle.normalizedField score) (coarseNode hJ s h i j) P.a _ ha _ _ _ hn
    have hb := hbd ⟨.node kk i j, ⟨0, hcount⟩⟩ rfl
    simp only [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery] at hb
    exact absurd this (not_lt.2 hb)
  | auxCov kk p =>
    by_contra hn
    obtain ⟨i, hi⟩ := dirKL_probe_fail_exists prior (Oracle.normalizedField score) (s + 3 * h) P.a k.cCov P.L ha _ _
      (q.2 (.auxCov kk p)) hn
    have := hbd ⟨.auxCov kk p, i⟩ rfl
    simp only [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery] at this
    exact absurd hi (not_lt.2 this)
  | validation i j =>
    intro hns
    have hcount : 0 < dirApproxV3KLEvalCount P (.validation i j) := by
      show 0 < (if i.val ≠ 0 ∧ j.val = 0 then 0 else 1)
      split_ifs
      all_goals omega
    by_contra hn
    have := dirKL_est_fail prior (Oracle.normalizedField score) (dirApproxValNode hNv s h i j) P.a _ ha _ _ _ hn
    have hb := hbd ⟨.validation i j, ⟨0, hcount⟩⟩ rfl
    simp only [dirApproxV3KLEvalThreshold, dirKLAsmThresholds, dirApproxV3KLEvalTime, dirApproxV3KLSlotTime,
      dirKLAsmEvalQuery] at hb
    exact absurd this (not_lt.2 hb)

variable {prior P hJ hNv s h score k kn kv Ec kl}

/-- A reached slot whose false acceptance event holds lies in the delivered false decisions. -/
theorem dirKLAsmFlag_subset_goodDeliv (σ : DirApproxV3KLSlot P) {q : Ω}
    (hr : q ∈ dirApproxV3KLReach P hJ s h score σ)
    (hf : q ∈ dirKLAsmFlag prior P hJ hNv s h score k kn kv Ec kl σ) :
    q ∈ dirKLGoodDeliv prior P hJ hNv s h score k kn kv Ec kl := by
  rcases dirKLAsmFlag_subset σ hf with ((h1 | h2) | h3) | h4
  · exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨σ, hr, h1⟩)))
  · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨σ, hr, h2⟩)))
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨σ, hr, h3⟩))
  · exact Or.inr h4

/-- A reached evaluation slot after a rejecting test is not reached. -/
theorem not_reach_of_reject {σ τ : DirApproxV3KLSlot P} {q : Ω} (hτ : τ < σ)
    (hq : q ∉ dirApproxV3KLDecisionSet P hJ s h score τ) :
    q ∉ dirApproxV3KLReach P hJ s h score σ :=
  fun hr => hq (hr τ hτ)

end Generic

/-! ### The address events of the literal exception -/

section Events

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

local notation "Ωc" => EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι

/-- **Raw-call failure at the addresses** (`eq:prescribed-score-error`, single uniform threshold `θ = c_cov √a_h L_h`): some evaluation `e` of the coarse step that is
reached (all tests before its slot accepted) has raw error `‖q.point + noiseScale • raw - m(q.point)‖ > θ` at its query point. -/
def dirKLLitAddrFail (θ : ℝ) : Set Ωc :=
  ⋃ e : DirApproxV3KLEval (schedParams S h),
    dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score e.1 ∩
      {q | θ < ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
        (dirApproxV3KLEvalTime (schedParams S h).a
          (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
        (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖}

/-- **Replica failure at the addresses**: the arrays of the starting run and of the Euler runs were executed (the last Euler slot is reached) and some forward KL replica
`Ŝ_{KL,i}` differs by more than `c_rep/𝔏₂` from the replica with exact means at the same query points and cache. -/
def dirKLLitReplicaAddr (c_rep : ℝ) : Set Ωc :=
  dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score (.eulerCov (Fin.last (schedParams S h).J)) ∩
    {q | ∃ i : Fin (schedParams S h).Jcov, c_rep / S.L2 <
      |Tests.klReplicaErrorAt prior (Oracle.normalizedField score) s (Real.exp (3 * h)) (S.prec h) S.J S.J
        (fun z => z) (fun z => dirApproxV3Cache score s z) i (q.1, (dirApproxV3KLToSeeds q.2).gauss)|}

variable {S h prior score s}

theorem mem_dirKLLitAddrFail_iff (θ : ℝ) (q : Ωc) :
    q ∈ dirKLLitAddrFail S h prior score s θ ↔
      ∃ e : DirApproxV3KLEval (schedParams S h),
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score e.1 ∧
          θ < ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
            (dirApproxV3KLEvalTime (schedParams S h).a
              (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
            (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ := by
  simp [dirKLLitAddrFail]

/-- A higher threshold gives a smaller event. -/
theorem dirKLLitAddrFail_anti {θ θ' : ℝ} (hθ : θ ≤ θ') :
    dirKLLitAddrFail S h prior score s θ' ⊆ dirKLLitAddrFail S h prior score s θ := by
  intro q hq
  obtain ⟨e, he, hlt⟩ := (mem_dirKLLitAddrFail_iff θ' q).1 hq
  exact (mem_dirKLLitAddrFail_iff θ q).2 ⟨e, he, lt_of_le_of_lt hθ hlt⟩

/-- A larger replica tolerance gives a smaller event. -/
theorem dirKLLitReplicaAddr_anti {c c' : ℝ} (hc : c ≤ c') :
    dirKLLitReplicaAddr S h prior score s c' ⊆ dirKLLitReplicaAddr S h prior score s c := by
  rintro q ⟨hr, i, hi⟩
  refine ⟨hr, i, lt_of_le_of_lt ?_ hi⟩
  have := S.L2_pos
  gcongr

/-- **Early rejection excludes later evaluations**: after a rejecting test at `τ`, no evaluation of a later slot is reached, so it contributes to no failure. -/
theorem not_mem_dirKLLitAddrFail_of_reject {θ : ℝ} {q : Ωc} {τ : DirApproxV3KLSlot (schedParams S h)}
    (hq : q ∉ dirApproxV3KLDecisionSet (schedParams S h) (schedParams_two_le_J S h) s h score τ)
    (hfail : ∀ e : DirApproxV3KLEval (schedParams S h), e.1 ≤ τ →
      ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
        (dirApproxV3KLEvalTime (schedParams S h).a
          (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
        (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ ≤ θ) :
    q ∉ dirKLLitAddrFail S h prior score s θ := by
  intro hmem
  obtain ⟨e, he, hlt⟩ := (mem_dirKLLitAddrFail_iff θ q).1 hmem
  by_cases hle : e.1 ≤ τ
  · exact absurd (hfail e hle) (not_le.2 hlt)
  · exact not_reach_of_reject (not_le.1 hle) hq he

/-- **The median score error from the replicas**: if the last Euler slot is reached and no replica is off by more than `c_rep/𝔏₂ ≤ η`, the median score error of the
forward KL statistic is at most `η` (the median is 1-Lipschitz; the implication is one-way). -/
theorem dirKLLit_median_le_of_not_replicaAddr {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) {q : Ωc}
    (hn : q ∉ dirKLLitReplicaAddr S h prior score s c_rep)
    (hr : q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score
      (.eulerCov (Fin.last (schedParams S h).J))) :
    |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) (schedParams S h).a
        (schedParams S h).J (schedParams S h).Jcov q.1 (dirApproxV3Cache score s q.1)
        (dirApproxV3KLToSeeds q.2).gauss -
      Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) (schedParams S h).a (schedParams S h).J
        (schedParams S h).Jcov q.1 (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤
      (klSched S h).η := by
  have hJc : 0 < (schedParams S h).Jcov := by
    have := schedParams_two_le_J S h
    show 0 < S.J
    exact lt_of_lt_of_le (by norm_num) this
  have hnr : ∀ i : Fin (schedParams S h).Jcov, |Tests.klReplicaErrorAt prior (Oracle.normalizedField score) s
      (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z) (fun z => dirApproxV3Cache score s z) i
      (q.1, (dirApproxV3KLToSeeds q.2).gauss)| ≤ c_rep / S.L2 := by
    intro i
    by_contra hi
    exact hn ⟨hr, i, not_le.1 hi⟩
  have h1 := Tests.approxKLFieldStatistic_sub_exact_le prior (Oracle.normalizedField score) s (Real.exp (3 * h))
    (schedParams S h).a (c_rep / S.L2) (schedParams S h).J (schedParams S h).Jcov q.1
    (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss hJc (fun i => hnr i)
  refine h1.trans ?_
  have hη : (klSched S h).η = dirKLRepConst / S.L2 := rfl
  rw [hη]
  have := S.L2_pos
  gcongr

end Events

/-! ### First-failure transport -/

section Transport

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

local notation "Ωc" => EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι

include G hlo hhi

/-- **First-failure transport (deterministic).**  Let `q` reach slot `σ`, outside the starting failure and the false decisions (weak-side flags and the forward KL flag).  If every
earlier reached evaluation has raw error at most the uniform threshold `θ = c_cov √a_h L_h` and, past the last Euler slot, no forward KL replica is off by more than `c_rep/𝔏₂`
(`c_rep ≤ dirKLRepConst`), then `q` is retained at `σ` (reached with no earlier failure of the side conditions and no false decision) and has the localization (without the forward KL part)
and the anchor accuracy of `σ`. -/
theorem dirKLLit_retained_of_rawGoodBefore {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst)
    {σ : DirApproxV3KLSlot (schedParams S h)} {q : Ωc}
    (hr : q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ)
    (hstart : q ∉ dirKLMsStartFail S h prior score s)
    (hrand : q ∉ dirKLMsFalseDecision S h prior score s)
    (hraw : ∀ τ < σ, ∀ e : DirApproxV3KLEval (schedParams S h), e.1 = τ →
      q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ →
      ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
        (dirApproxV3KLEvalTime (schedParams S h).a
          (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
        (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ ≤
        S.X.cCov * Real.sqrt (S.prec h) * S.tol h)
    (hrep : (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ →
      q ∉ dirKLLitReplicaAddr S h prior score s c_rep) :
    q ∈ dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) σ ∩
      dirKLGoodLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta)
        (klSched S h) σ ∩
      dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) σ := by
  have h0 : 1 / 10 ^ 6 ≤ dirKLPredTheta := by unfold dirKLPredTheta; norm_num
  have h1 : dirKLPredTheta ≤ 1 / 330 := by unfold dirKLPredTheta; norm_num
  have Gd := dirKLPred_guards G hlo hhi
  have ha : 0 < (schedParams S h).a := S.prec_pos h
  have I := incl_sched G hlo hhi h0 h1 prior s score
  have hthr : ∀ e : DirApproxV3KLEval (schedParams S h),
      S.X.cCov * Real.sqrt (S.prec h) * S.tol h ≤ dirApproxV3KLEvalThreshold (schedParams S h)
        (dirKLAsmThresholds (schedParams S h) (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
          (knSched S h (dirKLPredTheta / 90)) (S.Ec h)) e := by
    intro e
    exact dirApproxV3KLEvalThreshold_ge (schedParams S h)
      (dirKLAsmThresholds (schedParams S h) (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
        (knSched S h (dirKLPredTheta / 90)) (S.Ec h))
      (θmin := S.X.cCov * Real.sqrt (S.prec h) * S.tol h) Gd.hEc le_rfl le_rfl le_rfl e
  have locAnc : ∀ u : DirApproxV3KLSlot (schedParams S h),
      q ∈ dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) u →
      q ∈ dirKLGoodLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score (kSide S dirKLPredTheta)
        (klSched S h) u ∧
      q ∈ dirKLAsmAnc prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) u := by
    intro u hRu
    cases u with
    | cache => exact ⟨mem_univ _, mem_univ _⟩
    | startCov =>
      have hst : q ∈ dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score
          (kSide S dirKLPredTheta) (klSched S h) .startCov := by
        simpa [dirKLMsStartFail] using hstart
      exact ⟨hst, I.startAnc q hRu⟩
    | eulerCov l => exact I.euler l q hRu
    | node kk i j => exact ⟨mem_univ _, I.node kk i j q hRu⟩
    | auxCov kk pt => exact I.aux kk pt q hRu
    | validation i j => exact ⟨mem_univ _, I.val i j q hRu⟩
  have key : ∀ σ' : DirApproxV3KLSlot (schedParams S h),
      q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ' →
      (∀ τ < σ', ∀ e : DirApproxV3KLEval (schedParams S h), e.1 = τ →
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ →
        ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ ≤
          S.X.cCov * Real.sqrt (S.prec h) * S.tol h) →
      ((.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ' →
        q ∉ dirKLLitReplicaAddr S h prior score s c_rep) →
      q ∈ dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
        (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
        (klSched S h) σ' := by
    intro σ'
    induction σ' using WellFoundedLT.induction with
    | _ σ' ih =>
      intro hr' hraw' hrep'
      refine ⟨hr', fun u hu => ?_⟩
      have hru : q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score u :=
        dirApproxV3KLReach_mono u σ' hu hr'
      have hRu := ih u hu hru (fun τ hτ => hraw' τ (hτ.trans hu)) (fun hl => hrep' (hl.trans hu))
      obtain ⟨hGL, hAn⟩ := locAnc u hRu
      have hS : q ∈ dirKLAsmScore prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
          score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90))
          (S.Ec h) (klSched S h) u := by
        refine dirKLAsmScore_of_evalBounds prior (schedParams S h) (schedParams_two_le_J S h)
          (schedParams_Nval_pos S h) s h score _ _ _ _ _ ha u q (fun e he => ?_) (fun hl => ?_)
        · exact (hraw' u hu e he hru).trans (hthr e)
        · have hlt : (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ' := by
            rw [← hl]; exact hu
          exact dirKLLit_median_le_of_not_replicaAddr hc (hrep' hlt) (hl ▸ hru)
      have hLoc : q ∈ dirKLAsmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score
          (kSide S dirKLPredTheta) (klSched S h) u := by
        cases u with
        | eulerCov l =>
          by_cases hl : l = Fin.last (schedParams S h).J
          · subst hl
            refine ⟨hGL, fun _ => ?_⟩
            by_cases hconc : q ∈ dirKLConclSet prior (schedParams S h) (schedParams_two_le_J S h) s h score (S.Ec h)
                (.eulerCov (Fin.last (schedParams S h).J))
            · exact I.last q hRu hconc
            · exfalso
              apply hrand
              have hside : q ∈ dirKLSide prior (schedParams S h) (schedParams_two_le_J S h) s h score
                  (kSide S dirKLPredTheta) (S.Ec h) (.eulerCov (Fin.last (schedParams S h).J)) := ⟨hGL, hAn, hS.1⟩
              exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨.eulerCov (Fin.last (schedParams S h).J), hru,
                ⟨⟨hr' _ hu, hside⟩, hconc⟩⟩)))
          · exact ⟨hGL, fun h' => absurd h' hl⟩
        | cache => exact hGL
        | startCov => exact hGL
        | node _ _ _ => exact hGL
        | auxCov _ _ => exact hGL
        | validation _ _ => exact hGL
      have hSide : q ∈ dirKLAsmSide prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
          score (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90))
          (S.Ec h) (klSched S h) u := ⟨⟨hLoc, hAn⟩, hS⟩
      refine ⟨hSide, fun hb => hrand ?_⟩
      exact dirKLAsmFlag_subset_goodDeliv u hru ⟨hSide, hb⟩
  have hRet := key σ hr hraw hrep
  exact ⟨⟨hRet, (locAnc σ hRet).1⟩, (locAnc σ hRet).2⟩

/-- **The literal address events lie in a union with known structure** (`E3`).  For every retention event `RetAll`, a history with a failing reached evaluation at the
uniform threshold `θ = c_cov √a_h L_h`, or with a replica failure at tolerance `c_rep/𝔏₂` (`c_rep ≤ dirKLRepConst`), lies in

* the starting failure `dirKLMsStartFail`,
* the false decisions `dirKLMsFalseDecision`,
* the complement of `RetAll`,
* the first raw failure of the retained family `dirKLGoodRetE` (reached with no earlier failure of the side conditions, the localization without the forward KL part, the anchor
  accuracy, `RetAll`) at the thresholds `DirApproxV3KLThresholds.uniform θ` (the family bounded by `dirApproxV3KL_firstScoreFailure_le_sched`, the cache included), or
* the replica failure retained at the last Euler slot.

The union is not disjoint and the events are not independent. -/
theorem dirKLLit_subset_union {c_rep : ℝ} (hc : c_rep ≤ dirKLRepConst) (RetAll : Set Ωc) :
    dirKLLitAddrFail S h prior score s (S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ∪
        dirKLLitReplicaAddr S h prior score s c_rep ⊆
      dirKLMsStartFail S h prior score s ∪ dirKLMsFalseDecision S h prior score s ∪ RetAllᶜ ∪
      (⋃ e : DirApproxV3KLEval (schedParams S h),
        dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) RetAll e ∩
        {q | dirApproxV3KLEvalThreshold (schedParams S h)
            (DirApproxV3KLThresholds.uniform (S.X.cCov * Real.sqrt (S.prec h) * S.tol h)) e <
          ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
            (dirApproxV3KLEvalTime (schedParams S h).a
              (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
            (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖}) ∪
      (dirKLLitReplicaAddr S h prior score s c_rep ∩
        dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) (.eulerCov (Fin.last (schedParams S h).J))) := by
  intro q hq
  by_cases hs0 : q ∈ dirKLMsStartFail S h prior score s
  · exact Or.inl (Or.inl (Or.inl (Or.inl hs0)))
  by_cases hd0 : q ∈ dirKLMsFalseDecision S h prior score s
  · exact Or.inl (Or.inl (Or.inl (Or.inr hd0)))
  by_cases hR0 : q ∈ RetAll
  swap
  · exact Or.inl (Or.inl (Or.inr hR0))
  set θ := S.X.cCov * Real.sqrt (S.prec h) * S.tol h with hθdef
  -- the last Euler slot, retained, from a replica failure and no raw failure before it
  have hrepCase : q ∈ dirKLLitReplicaAddr S h prior score s c_rep →
      (∀ τ < (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)),
        ∀ e : DirApproxV3KLEval (schedParams S h), e.1 = τ →
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ →
        ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ ≤
          θ) →
      q ∈ dirKLLitReplicaAddr S h prior score s c_rep ∩
        dirKLAsmRetained prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) (.eulerCov (Fin.last (schedParams S h).J)) := by
    intro hrep hraw
    exact ⟨hrep, (dirKLLit_retained_of_rawGoodBefore G hlo hhi prior score s hc hrep.1 hs0 hd0 hraw
      (fun hl => absurd hl (lt_irrefl _))).1.1⟩
  by_cases hF : q ∈ dirKLLitAddrFail S h prior score s θ
  · -- a minimal slot with a failing reached evaluation
    have hne : {τ : DirApproxV3KLSlot (schedParams S h) | ∃ e : DirApproxV3KLEval (schedParams S h), e.1 = τ ∧
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ ∧
        θ < ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖}.Nonempty := by
      obtain ⟨e, he, hlt⟩ := (mem_dirKLLitAddrFail_iff θ q).1 hF
      exact ⟨e.1, e, rfl, he, hlt⟩
    obtain ⟨σ0, ⟨e0, he0, hr0, hlt0⟩, hmin⟩ := (Set.toFinite _).exists_minimal hne
    have hrawMin : ∀ τ < σ0, ∀ e : DirApproxV3KLEval (schedParams S h), e.1 = τ →
        q ∈ dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score τ →
        ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
          (dirApproxV3KLEvalTime (schedParams S h).a
            (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
          (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖ ≤
          θ := by
      intro τ hτ e he hre
      by_contra hn
      exact absurd (hmin ⟨e, he, hre, not_le.1 hn⟩ hτ.le) (not_le.2 hτ)
    by_cases hcase : (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ0 ∧
        q ∈ dirKLLitReplicaAddr S h prior score s c_rep
    · exact Or.inr (hrepCase hcase.2 (fun τ hτ => hrawMin τ (hτ.trans hcase.1)))
    · have hrep : (.eulerCov (Fin.last (schedParams S h).J) : DirApproxV3KLSlot (schedParams S h)) < σ0 →
          q ∉ dirKLLitReplicaAddr S h prior score s c_rep := fun hl hm => hcase ⟨hl, hm⟩
      obtain ⟨⟨hRet, hGL⟩, hAn⟩ := dirKLLit_retained_of_rawGoodBefore G hlo hhi prior score s hc hr0 hs0 hd0
        hrawMin hrep
      refine Or.inl (Or.inr (mem_iUnion.mpr ⟨e0, ⟨⟨⟨?_, ?_⟩, ?_⟩, hR0⟩, ?_⟩))
      · rw [he0]; exact hRet
      · rw [he0]; exact hGL
      · rw [he0]; exact hAn
      · rw [dirApproxV3KLEvalThreshold_uniform]; exact hlt0
  · -- no raw failure: the replica failure of the last Euler slot
    have hrep : q ∈ dirKLLitReplicaAddr S h prior score s c_rep := by
      rcases hq with hq | hq
      · exact absurd hq hF
      · exact hq
    refine Or.inr (hrepCase hrep ?_)
    intro τ _ e he hre
    by_contra hn
    exact hF ((mem_dirKLLitAddrFail_iff θ q).2 ⟨e, he ▸ hre, not_le.1 hn⟩)

omit G hlo hhi in
/-- **The first raw failure of the retained family at the uniform threshold `θ = c_cov √a_h L_h`** (cache included): the weighted measure of the first union piece of
`dirKLLit_subset_union` is at most `(256 C₀⁴ C_dom/(c_cov² c_a)) 𝔏₂⁹ h̄ ε_sc²/η`, from `dirApproxV3KL_firstScoreFailure_le_sched` at `DirApproxV3KLThresholds.uniform θ`.  The
measure `μ` is arbitrary (in the application, `μ_start ⊗ ν` with `μ_start ≤ q_s` finite) and the domination `hdom` of the restricted query laws of the retained family is a
hypothesis. -/
theorem dirKLLit_firstFailure_le_of_dom (hscore : Measurable (Function.uncurry score)) (RetAll : Set Ωc)
    (μ : Measure Ωc) (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : ∀ e : DirApproxV3KLEval (schedParams S h),
      dirApproxV3KLEvalTime (schedParams S h).a
        (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e ≤ umax)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdom : ∀ e : DirApproxV3KLEval (schedParams S h),
      Oracle.restrictedQueryLaw μ
        (dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) RetAll e)
        (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e) ≤
      ENNReal.ofReal Cd • Channel.outputLaw prior
        (dirApproxV3KLEvalTime (schedParams S h).a
          (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)) :
    μ (⋃ e : DirApproxV3KLEval (schedParams S h),
        dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
          (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
          (klSched S h) RetAll e ∩
        {q | dirApproxV3KLEvalThreshold (schedParams S h)
            (DirApproxV3KLThresholds.uniform (S.X.cCov * Real.sqrt (S.prec h) * S.tol h)) e <
          ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score)
            (dirApproxV3KLEvalTime (schedParams S h).a
              (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) e)
            (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score e q)‖}) ≤
      ENNReal.ofReal ((256 * S.c.C0 ^ 4 * Cd / (S.X.cCov ^ 2 * S.c.ca)) * S.L2 ^ 9 * S.sched.barH h *
        εsc ^ 2 / S.eta) :=
  dirApproxV3KL_firstScoreFailure_le_sched S (DirApproxV3KLThresholds.uniform (S.X.cCov * Real.sqrt (S.prec h) * S.tol h))
    le_rfl le_rfl le_rfl le_rfl prior (Oracle.normalizedField score) (Oracle.measurable_normalizedField hscore)
    (dirApproxV3KLSlotTime (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h) μ
    (dirKLGoodRetE prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90)) (knSched S h (dirKLPredTheta / 90)) (S.Ec h)
      (klSched S h) RetAll)
    (dirKLAsmEvalQuery (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score)
    (fun e => measurable_dirKLAsmEvalQuery (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score hscore e)
    umax εsc hass hu hCd hdom

end Transport

end SqrtDiffusion.Algorithm.DirectApprox
