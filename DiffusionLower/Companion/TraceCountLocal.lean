import DiffusionLower.Companion.CachedStateSimulation

/-!
# Literal evaluation counts of finite adaptive rounds

These deterministic identities count the actual raw trace, including rejected
predictor tests. Reserved allowances and statistical guarantees are not inputs.
Contract independently reviewed by sec6_source and released by the coordinator.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory
open scoped Classical

namespace DiffusionLower.Companion.TraceCountLocal

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.DirectApprox
open ObservableControl SeededAdaptiveProgram CachedStateSimulation

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched

/-- Both summands are interpreter trace lengths, with the original guards. -/
def literalRoundCost (score : ℝ → Pt S → Pt S) (N : ℕ)
    (r : Rec S) (row : Row T data sched) : ℕ :=
  (if r.phase = 1 ∧ Item.valid S r.cur ∧ ¬ OutOfBudget S N r.Q
    then itemCalls S score r.cur r.z row.1 else 0) +
  (if r.phase = 2 then
    (run score (corrProg T data sched score r.cur (r.z, r.sd) row.2)).2.length else 0)

theorem ready_trace_length (score : ℝ → Pt S → Pt S) (N : ℕ)
    (r : Rec S) (sd : Seeds S) :
    (run score (readyProgram T data sched N r sd)).2.length =
      if Item.valid S r.cur ∧ ¬ OutOfBudget S N r.Q then itemCalls S score r.cur r.z sd else 0 := by
  by_cases hv : Item.valid S r.cur
  · by_cases hb : OutOfBudget S N r.Q
    · simp [readyProgram, hv, hb, run]
    · by_cases hboundary : r.cur.1 = 1
      · simp only [readyProgram, hv, not_true_eq_false, ite_false, hb, hboundary, ite_true,
          run_map, true_and, not_false_eq_true, itemCalls]
        rw [(dirApproxV3CacheProgram_exactCalls _ _).run_length score, bndCalls_eq]
      · simp [readyProgram, hv, hb, hboundary, run_map, itemCalls, coarseCalls]
  · simp [readyProgram, hv, run]

theorem step_trace_length (score : ℝ → Pt S → Pt S) (N : ℕ)
    (state : State T data sched) (row : Row T data sched)
    (hstate : StrongMemory T data sched score state) :
    (run score (stepProgram T data sched N state row)).2.length =
      literalRoundCost T data sched score N state.1 row := by
  match hp : state.1.phase with
  | 0 => simp [stepProgram, hp, run, literalRoundCost]
  | 1 =>
    rw [run_step_ready T data sched N state row score hp, ready_trace_length]
    simp [literalRoundCost, hp]
  | 2 =>
    obtain ⟨hv, hmem⟩ := hstate.2 hp
    rw [run_step_corrector T data sched N state row score _ hp hmem,
      storedCorrector_eq_wired T data sched state.1 row score hv]
    simp [literalRoundCost, hp]
  | 3 => simp [stepProgram, hp, run, literalRoundCost]
  | n + 4 => simp [stepProgram, hp, run, literalRoundCost]

theorem literalRoundCost_eraseException (score : ℝ → Pt S → Pt S) (N : ℕ)
    (r : Rec S) (row : Row T data sched) :
    literalRoundCost T data sched score N (eraseException S r) row =
      literalRoundCost T data sched score N r row := rfl

/-- Every ready branch stores the fresh predictor seed, including rejection. -/
theorem sourceStep_sd (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (N : ℕ) (r : Rec S) (row : Row T data sched)
    (hp : r.phase = 1) :
    (sourceStep T data sched prior score N r row).sd = row.1 := by
  simp only [sourceStep, hp]
  unfold readyG
  split_ifs <;> rfl

theorem literalRoundCost_eq_cost (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (hscore : Measurable (Function.uncurry score))
    (N : ℕ) (r : ℕ → Rec S) (tape : ℕ → CΩ T data sched)
    (i : ℕ) (row : Row T data sched)
    (hnext : r (i + 1) = sourceStep T data sched prior score N (r i) row)
    (htape : tape i = row.2) :
    literalRoundCost T data sched score N (r i) row =
      predCost score N r i + corrCost score
        (corrCP (T := T) (data := data) (sched := sched) score hscore) r tape i := by
  unfold literalRoundCost predCost corrCost Exec
  congr 1
  · split_ifs with h
    · rw [hnext, sourceStep_sd T data sched prior score N (r i) row h.1]
    · rfl
  · rw [htape]
    rfl

/-- Exact finite trace sum; all structural trajectory assumptions are explicit
here and are discharged for the concrete analytical history in TraceCount. -/
theorem rounds_trace_length (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (hscore : Measurable (Function.uncurry score))
    (N : ℕ) (rows : Fin (nMax S) → Row T data sched)
    (r : ℕ → Rec S) (tape : ℕ → CΩ T data sched)
    (fuel start : ℕ) (hbound : start + fuel ≤ nMax S)
    (state : State T data sched) (hstate : StrongMemory T data sched score state)
    (hr : state.1 = eraseException S (r start))
    (hnext : ∀ i (_hi : start ≤ i) (hj : i < start + fuel),
      r (i + 1) = sourceStep T data sched prior score N (r i) (rows ⟨i, by omega⟩))
    (htape : ∀ i (_hi : start ≤ i) (hj : i < start + fuel), tape i = (rows ⟨i, by omega⟩).2) :
    (run score (roundsProgram T data sched N rows fuel start hbound state)).2.length =
      ∑ i ∈ Finset.Ico start (start + fuel),
        (predCost score N r i + corrCost score
          (corrCP (T := T) (data := data) (sched := sched) score hscore) r tape i) := by
  induction fuel generalizing start state with
  | zero => simp [roundsProgram, run]
  | succ fuel ih =>
    rw [run_rounds_succ]
    dsimp only
    rw [List.length_append, step_trace_length T data sched score N state _ hstate, hr,
      literalRoundCost_eraseException,
      literalRoundCost_eq_cost T data sched prior score hscore N r tape start _
        (hnext start (by omega) (by omega)) (htape start (by omega) (by omega))]
    obtain ⟨hmem, hrec⟩ := step_simulation T data sched prior score N state
      (rows ⟨start, by omega⟩) hstate
    rw [hr, sourceStep_eraseException, ← hnext start (by omega) (by omega)] at hrec
    rw [ih (start + 1) (by omega) _ hmem hrec
      (fun i hi hj => hnext i (by omega) (by omega))
      (fun i hi hj => htape i (by omega) (by omega))]
    rw [show start + 1 + fuel = start + (fuel + 1) by omega]
    exact (Finset.sum_eq_sum_Ico_succ_bot (show start < start + (fuel + 1) by omega)
      (fun i => predCost score N r i + corrCost score
        (corrCP (T := T) (data := data) (sched := sched) score hscore) r tape i)).symm

end DiffusionLower.Companion.TraceCountLocal
