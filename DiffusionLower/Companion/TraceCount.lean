import DiffusionLower.Companion.TraceCountLocal
import DiffusionLower.Companion.SeededHistoryPath

/-!
# The actual adaptive trace equals the original instrumented count

All intermediate trajectory, memory and tape hypotheses are discharged for the
one actual finite seeded program and its original metadata-preserving history.
This is a deterministic equality, independent of any history-law argument.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory
open scoped Classical

namespace DiffusionLower.Companion.TraceCount

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open ObservableControl SeededAdaptiveProgram CachedStateSimulation SeededHistoryLaw TraceCountLocal

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched

/-- Literal raw score-evaluation count, with the original history and actual
corrector tape. Rejected tests, boundary cache calls, and idle rounds retain
their original semantics. There is no reserved-count or law premise. -/
theorem adaptive_trace_eq_execCalls (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (hscore : Measurable (Function.uncurry score))
    (N : ℕ) (seed : Seed T data sched) :
    (run score (adaptiveProgram T data sched N seed)).2.length =
      execCalls score N (corrCP (T := T) (data := data) (sched := sched) score hscore)
        (rr (analyticalHistory T data sched prior score N seed))
        (correctorTape T data sched seed) (nMax S) := by
  have hn : 0 < nMax S := by unfold nMax; omega
  rw [run_adaptiveProgram]
  dsimp only
  unfold execCalls
  have hinit : (initRec S seed.1, (none : Option (Pending T data sched))).1 =
      eraseException S (rr (analyticalHistory T data sched prior score N seed) 1) := by
    rw [rr, dite_eq_left (by omega), analyticalHistory_init]
    rfl
  have hcount := rounds_trace_length T data sched prior score hscore N seed.2
    (rr (analyticalHistory T data sched prior score N seed)) (correctorTape T data sched seed)
    (nMax S - 1) 1 (by omega) (initRec S seed.1, none)
    (initialized_strongMemory T data sched score seed.1) hinit
    (fun i hi hj => by
      have himax : i < nMax S := by omega
      simpa only [rr, dite_eq_left (show i + 1 ≤ nMax S by omega),
        dite_eq_left (show i ≤ nMax S by omega)] using
        analyticalHistory_succ T data sched prior score N seed i hi himax)
    (fun i _ hj => correctorTape_lt T data sched seed i (by omega))
  simpa only [show 1 + (nMax S - 1) = nMax S by omega] using hcount

end DiffusionLower.Companion.TraceCount
