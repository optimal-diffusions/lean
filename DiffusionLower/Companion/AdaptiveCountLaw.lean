import DiffusionLower.Companion.InstrumentedCountMeasurability
import DiffusionLower.Companion.SeededHistoryLaw
import DiffusionLower.Companion.TraceCount

/-! # The actual adaptive trace integral on its concrete joint history law

Both the source integrand's measurability and every initialized path/count
identity have been proved before applying the pushforward integral formula.
-/
noncomputable section
set_option synthInstance.maxSize 1024
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.Companion.AdaptiveCountLaw
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open SeededAdaptiveProgram SeededHistoryLaw TraceCount InstrumentedCountMeasurability

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched

theorem trace_integral_eq_joint (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    (score : ℝ → Pt S → Pt S) (hscore : Measurable (Function.uncurry score)) (N : ℕ) :
    (∫⁻ seed, ((run score (adaptiveProgram T data sched N seed)).2.length : ℝ≥0∞)
      ∂SeededAdaptiveProgram.seedLaw T data sched) =
      ∫⁻ a, (execCalls score N (corrCP (T := T) (data := data) (sched := sched) score hscore)
        (rr a.1) a.2 (nMax S) : ℝ≥0∞) ∂jointLaw T data sched prior score N := by
  rw [jointLaw, lintegral_map (history_execCalls_measurable T data sched score hscore N)
    ((measurable_analyticalHistory T data sched prior score N hprior hscore).prodMk
      (measurable_correctorTape T data sched))]
  exact lintegral_congr fun seed => congrArg (fun n : ℕ => (n : ℝ≥0∞))
    (adaptive_trace_eq_execCalls T data sched prior score hscore N seed)

end DiffusionLower.Companion.AdaptiveCountLaw
