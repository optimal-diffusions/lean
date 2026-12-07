import SqrtDiffusion.Algorithm.Execution.FinePredictorDomain
import SqrtDiffusion.Algorithm.Execution.FinePredictorMeasurable

/-! # Source-facing executed fine predictor

This returns the stored predictor, not a corrected endpoint or a sampler reply.
It does not bound the whole local step by its reservation A. All results retain
arbitrary starting values and use the unchanged exact schedule and fine address.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram Predictor
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ schedule.hC)
variable (v : ExactFinePredictorAddress schedule x hx0 hx1) (z : ExactControllerValue data)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)

theorem exactFinePredictor_result :
    let interval := (exactGrid schedule x hx0 hx1).intervalView v.val
    let result := (run score (exactFinePredictorProgram schedule x hx0 hx1 v z)).1
    result.1 = Oracle.normalizedField score interval.left z ∧
    ∀ u, fineStoredEval schedule.common.two_le_J interval.left interval.length z result.1 result.2 u =
      directFineFieldPredictor schedule.common.two_le_J interval.left interval.length z
        (Oracle.normalizedField score) u := by
  exact ⟨run_finePredictor_cache _ _ _ _ _ _, fun u => run_finePredictor_source _ _ _ _ _ u⟩

theorem exactFinePredictor_score_count :
    (run score (exactFinePredictorProgram schedule x hx0 hx1 v z)).2.length =
      1 + schedule.common.J * (schedule.common.J - 1) :=
  (exactFinePredictor_call_count schedule x hx0 hx1 v z).run_length score

/-- Arbitrary raw-reply paths cannot exceed the exact bound, including partial paths. -/
theorem exactFinePredictor_prefix_count {trace : List (ScoreEvent (Fin data.d))}
    {tail : ScoreProgram (Fin data.d) (ExactControllerValue data × FineStored schedule.common.J (Fin data.d))}
    (hr : Prefix (exactFinePredictorProgram schedule x hx0 hx1 v z) trace tail) :
    trace.length ≤ 1 + schedule.common.J * (schedule.common.J - 1) :=
  (exactFinePredictor_call_count schedule x hx0 hx1 v z).prefix_length_le hr

/-- On every raw-reply path the exact number of calls leaves a return instruction. -/
theorem exactFinePredictor_prefix_done {trace : List (ScoreEvent (Fin data.d))}
    {tail : ScoreProgram (Fin data.d) (ExactControllerValue data × FineStored schedule.common.J (Fin data.d))}
    (hr : Prefix (exactFinePredictorProgram schedule x hx0 hx1 v z) trace tail)
    (hn : trace.length = 1 + schedule.common.J * (schedule.common.J - 1)) :
    ∃ result, tail = .done result :=
  (exactFinePredictor_call_count schedule x hx0 hx1 v z).prefix_done hr hn

/-- The actual fixed-score run supplies a completed operational trace. -/
theorem exactFinePredictor_terminates :
    ∃ result trace, run score (exactFinePredictorProgram schedule x hx0 hx1 v z) = (result, trace) ∧
      Replies (exactFinePredictorProgram schedule x hx0 hx1 v z) result trace ∧
      trace.length = 1 + schedule.common.J * (schedule.common.J - 1) :=
  ⟨_, _, rfl, run_replies score _, exactFinePredictor_score_count schedule x hx0 hx1 v z score⟩

theorem measurable_exactFinePredictor
    (hscore : Measurable (Function.uncurry score)) :
    Measurable (fun z : ExactControllerValue data =>
      run score (exactFinePredictorProgram schedule x hx0 hx1 v z)) :=
  measurable_finePredictor_run _ _ _ score hscore _

end SqrtDiffusion.Algorithm
