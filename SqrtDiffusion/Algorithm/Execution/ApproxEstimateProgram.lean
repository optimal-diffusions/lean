import SqrtDiffusion.Algorithm.Execution.ExactMomentProgram
import SqrtDiffusion.Algorithm.Execution.ShortCircuitSequence
import SqrtDiffusion.Tests.CovarianceRun

/-! # Physical instructions for the approximate-score estimates and the covariance test

Appendix `sec:approximate-score-details` of the pinned manuscript.  The programs below are built
before any score is supplied (as in `ScoreProgram.lean`); the interpreter alone calls the score.

* `approxEstimateProgram`: the posterior mean estimate `m̂^est` at a nominal point
  (`sec:posterior-mean-estimation`), through the two branches of `Oracle.runEstimate`:
  fine (the anchor alone, one score evaluation) and coarse (anchor, then the evaluation at
  `x^est` built from the stored anchor, two score evaluations).  The program returns the
  existing `Oracle.EstimateRun`, and `run_approxEstimateProgram` identifies the interpreted
  result with `Oracle.runEstimate` for the field `Oracle.normalizedField score`.
* `approxCovarianceProgram`: the covariance test at a nominal point
  (`sec:approximate-cov-test-construction`): one anchor evaluation, stored, then `2 J_cov`
  evaluations at the positive and negative query points in `Fin` order.  The interpreted result is
  the existing `Tests.CovarianceRun` (`Tests.runCovariance`).
* `approxExactCalls_sequenceSum`: the variable-count version of `exactCalls_sequence`.

No test decision, no tolerance and no Picard data occur here.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### A variable-count sequencing lemma -/

/-- The number of score evaluations of a finite sequence is the sum of the slot counts. -/
theorem approxExactCalls_sequenceSum {X : Type*} (n : ℕ) (m : Fin n → ℕ)
    (p : Fin n → ScoreProgram ι X) (h : ∀ i, ExactCalls (m i) (p i)) :
    ExactCalls (∑ i, m i) (ScoreProgram.sequence n p) := by
  induction n with
  | zero => simpa [ScoreProgram.sequence] using ExactCalls.done (Fin.elim0 : Fin 0 → X)
  | succ n ih =>
    have ht := ih (fun i => m i.succ) (fun i => p i.succ) (fun i => h i.succ)
    have hb := (h 0).bind
      (fun head => (ScoreProgram.sequence n (fun i => p i.succ)).map
        (fun (tail : Fin n → X) (i : Fin (n + 1)) =>
          Fin.cases (motive := fun _ => X) head tail i))
      (fun head => ht.map (fun (tail : Fin n → X) (i : Fin (n + 1)) =>
          Fin.cases (motive := fun _ => X) head tail i))
    rw [Fin.sum_univ_succ]
    simpa [ScoreProgram.sequence] using hb

/-! ### The posterior mean estimate -/

/-- The number of score evaluations of an estimate branch: fine 1, coarse 2. -/
def approxBranchCount : Oracle.EstimateBranch → ℕ
  | .fine => 1
  | .coarse => 2

/-- The query point `x^anc = (x + √a G₀)/b` at the time `u - log b`. -/
def approxAnchorEvaluation (u a : ℝ) (x g0 : E) : Oracle.ScoreEvaluation (ι := ι) :=
  ⟨u - Real.log (Oracle.queryScale a), Oracle.anchorQuery a x g0⟩

/-- The query point `x^est = (x + a m̂^anc + √a G₁)/b` at the time `u + log b`, built from the
stored anchor. -/
def approxEstimateEvaluation (u a : ℝ) (x anchor g1 : E) : Oracle.ScoreEvaluation (ι := ι) :=
  ⟨u + Real.log (Oracle.queryScale a), Oracle.estimateQuery a x anchor g1⟩

/-- The posterior mean estimate `m̂^est` at the nominal point `(u, x)` as physical instructions:
the anchor evaluation is stored; the coarse branch continues with the evaluation at `x^est`
computed from it, the fine branch returns the anchor. -/
def approxEstimateProgram (branch : Oracle.EstimateBranch) (u a : ℝ) (x g0 g1 : E) :
    ScoreProgram ι (Oracle.EstimateRun (ι := ι)) :=
  (normalizedAsk (approxAnchorEvaluation u a x g0)).bind fun m0 =>
    match branch with
    | .fine => .done ⟨Oracle.queryScale a • m0, [approxAnchorEvaluation u a x g0]⟩
    | .coarse =>
      (normalizedAsk (approxEstimateEvaluation u a x (Oracle.queryScale a • m0) g1)).map
        fun m1 => ⟨(Oracle.queryScale a)⁻¹ • m1,
          [approxAnchorEvaluation u a x g0,
           approxEstimateEvaluation u a x (Oracle.queryScale a • m0) g1]⟩

theorem approxEstimateProgram_exactCalls (branch : Oracle.EstimateBranch) (u a : ℝ)
    (x g0 g1 : E) : ExactCalls (approxBranchCount branch) (approxEstimateProgram branch u a x g0 g1) := by
  cases branch
  · simpa [approxEstimateProgram, approxBranchCount] using
      (normalizedAsk_exactCalls (approxAnchorEvaluation u a x g0)).bind _
        (fun m0 => ExactCalls.done _)
  · simpa [approxEstimateProgram, approxBranchCount, Nat.add_comm] using
      (normalizedAsk_exactCalls (approxAnchorEvaluation u a x g0)).bind _
        (fun m0 => (normalizedAsk_exactCalls _).map _)

/-- The interpreted estimate is the existing `Oracle.runEstimate` for the normalized field, with
its two (coarse) or one (fine) recorded evaluations and the matching raw physical events. -/
theorem run_approxEstimateProgram (score : ℝ → E → E) (branch : Oracle.EstimateBranch)
    (u a : ℝ) (x g0 g1 : E) :
    run score (approxEstimateProgram branch u a x g0 g1) =
      (Oracle.runEstimate branch (Oracle.normalizedField score) u a x g0 g1,
        (Oracle.runEstimate branch (Oracle.normalizedField score) u a x g0 g1).evaluations.map
          (scoreEvent score)) := by
  cases branch
  · simp only [approxEstimateProgram, run_bind, run_normalizedAsk]
    rfl
  · simp only [approxEstimateProgram, run_bind, run_normalizedAsk, run_map]
    rfl

theorem run_approxEstimateProgram_value (score : ℝ → E → E) (branch : Oracle.EstimateBranch)
    (u a : ℝ) (x g0 g1 : E) :
    (run score (approxEstimateProgram branch u a x g0 g1)).1.value =
      (Oracle.runEstimate branch (Oracle.normalizedField score) u a x g0 g1).value := by
  rw [run_approxEstimateProgram]

/-- The recorded evaluations are exactly the queries of the raw events, in order. -/
theorem approxEstimate_evaluations_eq_trace (score : ℝ → E → E)
    (branch : Oracle.EstimateBranch) (u a : ℝ) (x g0 g1 : E) :
    (run score (approxEstimateProgram branch u a x g0 g1)).1.evaluations =
      (run score (approxEstimateProgram branch u a x g0 g1)).2.map Prod.fst := by
  rw [run_approxEstimateProgram, List.map_map]
  simp [Function.comp_def, scoreEvent]

theorem approxEstimate_run_length (score : ℝ → E → E) (branch : Oracle.EstimateBranch)
    (u a : ℝ) (x g0 g1 : E) :
    (run score (approxEstimateProgram branch u a x g0 g1)).2.length = approxBranchCount branch :=
  (approxEstimateProgram_exactCalls branch u a x g0 g1).run_length score

/-- The fine branch ignores the second Gaussian array. -/
theorem approxEstimateProgram_fine_ignores_g1 (u a : ℝ) (x g0 g1 g1' : E) :
    approxEstimateProgram .fine u a x g0 g1 = approxEstimateProgram .fine u a x g0 g1' := rfl

/-! ### The covariance test -/

/-- The returned estimate of the positive or negative query, rescaled by `b⁻¹`. -/
def approxProbeEvaluation (u a : ℝ) (x anchor g : E) : Oracle.ScoreEvaluation (ι := ι) :=
  ⟨u + Real.log (Oracle.queryScale a), Oracle.estimateQuery a x anchor g⟩

/-- One probe index: positive then negative evaluation, each stored. -/
def approxProbePairProgram (u a : ℝ) (x anchor : E) (g : E × E) : ScoreProgram ι (E × E) :=
  (normalizedAsk (approxProbeEvaluation u a x anchor g.1)).bind fun p =>
    (normalizedAsk (approxProbeEvaluation u a x anchor g.2)).map fun m => (p, m)

/-- Pure assembly of the stored probe estimates, probes and RMS statistic. -/
def approxAssembleCovariance (u a : ℝ) (x anchor : E) (J : ℕ) (gs : Fin J → E × E)
    (raw : Fin J → E × E) : Tests.CovarianceRun (ι := ι) J :=
  let plus : Fin J → E := fun i => (Oracle.queryScale a)⁻¹ • (raw i).1
  let minus : Fin J → E := fun i => (Oracle.queryScale a)⁻¹ • (raw i).2
  let probes : Fin J → E := fun i => (Real.sqrt (2 * a))⁻¹ • (plus i - minus i)
  ⟨anchor, fun i => Oracle.estimateQuery a x anchor (gs i).1,
    fun i => Oracle.estimateQuery a x anchor (gs i).2, plus, minus, probes,
    Real.sqrt ((J : ℝ)⁻¹ * ∑ i, ‖probes i‖ ^ 2),
    Tests.covarianceQueryEvaluations u a x anchor J gs⟩

/-- The cached covariance test: `2 J` evaluations, positive then negative in `Fin` order. -/
def approxCovarianceCachedProgram (u a : ℝ) (x anchor : E) (J : ℕ) (gs : Fin J → E × E) :
    ScoreProgram ι (Tests.CovarianceRun (ι := ι) J) :=
  (ScoreProgram.sequence J fun i => approxProbePairProgram u a x anchor (gs i)).map
    (approxAssembleCovariance u a x anchor J gs)

/-- The full covariance test: the anchor evaluation, stored, then the cached test with exactly
that anchor. -/
def approxCovarianceProgram (u a : ℝ) (x g0 : E) (J : ℕ) (gs : Fin J → E × E) :
    ScoreProgram ι (Tests.CovarianceRun (ι := ι) J) :=
  (normalizedAsk (approxAnchorEvaluation u a x g0)).bind fun m0 =>
    (approxCovarianceCachedProgram u a x (Oracle.queryScale a • m0) J gs).map
      fun r => { r with evaluations := approxAnchorEvaluation u a x g0 :: r.evaluations }

theorem approxProbePairProgram_exactCalls (u a : ℝ) (x anchor : E) (g : E × E) :
    ExactCalls 2 (approxProbePairProgram u a x anchor g) := by
  simpa [approxProbePairProgram] using
    (normalizedAsk_exactCalls (approxProbeEvaluation u a x anchor g.1)).bind _
      (fun p => (normalizedAsk_exactCalls _).map _)

theorem approxCovarianceCachedProgram_exactCalls (u a : ℝ) (x anchor : E) (J : ℕ) (gs : Fin J → E × E) :
    ExactCalls (2 * J) (approxCovarianceCachedProgram u a x anchor J gs) := by
  have h := (exactCalls_sequence J 2 (fun i => approxProbePairProgram u a x anchor (gs i))
    (fun i => approxProbePairProgram_exactCalls u a x anchor (gs i))).map
      (approxAssembleCovariance u a x anchor J gs)
  simpa [approxCovarianceCachedProgram, Nat.mul_comm] using h

theorem approxCovarianceProgram_exactCalls (u a : ℝ) (x g0 : E) (J : ℕ) (gs : Fin J → E × E) :
    ExactCalls (1 + 2 * J) (approxCovarianceProgram u a x g0 J gs) := by
  simpa [approxCovarianceProgram] using
    (normalizedAsk_exactCalls (approxAnchorEvaluation u a x g0)).bind _
      (fun m0 => (approxCovarianceCachedProgram_exactCalls u a x _ J gs).map _)

/-- The raw events of the probe pairs, in `Fin` order, positive then negative. -/
def approxProbeEvents (u a : ℝ) (x : E) (score : ℝ → E → E) (anchor : E) (J : ℕ) (gs : Fin J → E × E) :
    List (ScoreEvent ι) :=
  (List.ofFn fun i : Fin J =>
    [scoreEvent score (approxProbeEvaluation u a x anchor (gs i).1),
     scoreEvent score (approxProbeEvaluation u a x anchor (gs i).2)]).flatten

theorem run_approxProbePairProgram (u a : ℝ) (x : E) (score : ℝ → E → E) (anchor : E) (g : E × E) :
    run score (approxProbePairProgram u a x anchor g) =
      (((approxProbeEvaluation u a x anchor g.1).evaluate score,
        (approxProbeEvaluation u a x anchor g.2).evaluate score),
       [scoreEvent score (approxProbeEvaluation u a x anchor g.1),
        scoreEvent score (approxProbeEvaluation u a x anchor g.2)]) := by
  simp only [approxProbePairProgram, run_bind, run_normalizedAsk, run_map]
  rfl

/-- The interpreted cached covariance test is the existing `Tests.runCovarianceCached`. -/
theorem run_approxCovarianceCachedProgram (u a : ℝ) (x : E) (score : ℝ → E → E) (ha : 0 < a) (anchor : E)
    (J : ℕ) (gs : Fin J → E × E) :
    run score (approxCovarianceCachedProgram u a x anchor J gs) =
      (Tests.runCovarianceCached (Oracle.normalizedField score) u a x anchor J gs,
        approxProbeEvents u a x score anchor J gs) := by
  have hb : Oracle.queryScale a ≠ 0 := (Oracle.queryScale_pos ha).ne'
  rw [approxCovarianceCachedProgram, run_map, run_sequence]
  simp only [run_approxProbePairProgram]
  refine Prod.ext ?_ ?_
  · simp only [approxAssembleCovariance, Tests.runCovarianceCached,
      Tests.covarianceProbeEstimate, Oracle.ScoreEvaluation.evaluate_eq]
    rfl
  · simp [approxProbeEvents, List.ofFn_eq_map]

theorem run_approxCovarianceProgram (u a : ℝ) (x : E) (score : ℝ → E → E) (ha : 0 < a) (g0 : E) (J : ℕ)
    (gs : Fin J → E × E) :
    run score (approxCovarianceProgram u a x g0 J gs) =
      (Tests.runCovariance (Oracle.normalizedField score) u a x g0 J gs,
        scoreEvent score (approxAnchorEvaluation u a x g0) ::
          approxProbeEvents u a x score (Oracle.queryScale a •
            (approxAnchorEvaluation u a x g0).evaluate score) J gs) := by
  simp only [approxCovarianceProgram, run_bind, run_normalizedAsk, run_map,
    run_approxCovarianceCachedProgram u a x score ha]
  refine Prod.ext ?_ ?_
  · rfl
  · rfl

theorem approxCovariance_run_length (u a : ℝ) (x : E) (score : ℝ → E → E) (g0 : E) (J : ℕ) (gs : Fin J → E × E) :
    (run score (approxCovarianceProgram u a x g0 J gs)).2.length = 1 + 2 * J :=
  (approxCovarianceProgram_exactCalls u a x g0 J gs).run_length score

end SqrtDiffusion.Algorithm.Execution
