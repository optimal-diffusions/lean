import SqrtDiffusion.Algorithm.Execution.ScoreProgram

/-! # Literal normalized score failures on returned raw program traces

The event is evaluated on retained physical replies. Only membership in an
actual run identifies these replies with the current approximate oracle.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι]
variable {X Y : Type*}
local notation "E" => EuclideanSpace ℝ ι

def scoreEventNormalizedError (prior : Measure E) [IsProbabilityMeasure prior]
    (e : ScoreEvent ι) : ℝ :=
  ‖e.1.point+Oracle.noiseScale e.1.time • e.2-Channel.posteriorMean prior e.1.time e.1.point‖

def rawScoreTraceFailure (prior : Measure E) [IsProbabilityMeasure prior]
    (threshold : Oracle.ScoreEvaluation (ι := ι)→ℝ) (trace : List (ScoreEvent ι)) : Prop :=
  ∃ e∈trace, threshold e.1<scoreEventNormalizedError prior e

theorem scoreEventNormalizedError_run_eq (prior : Measure E) [IsProbabilityMeasure prior]
    (score : ℝ→E→E) (p : ScoreProgram ι X) (e : ScoreEvent ι)
    (he : e∈(ScoreProgram.run score p).2) :
    scoreEventNormalizedError prior e=
      ‖Oracle.normalizedField score e.1.time e.1.point-Channel.posteriorMean prior e.1.time e.1.point‖ := by
  have hr := ScoreProgram.run_answers score p e he
  simp only [scoreEventNormalizedError,hr,Oracle.normalizedField,
    Oracle.ScoreEvaluation.variance,Oracle.ScoreEvaluation.physicalPoint]

theorem rawScoreTraceFailure_nil (prior : Measure E) [IsProbabilityMeasure prior]
    (threshold : Oracle.ScoreEvaluation (ι := ι)→ℝ) : ¬rawScoreTraceFailure prior threshold [] := by simp [rawScoreTraceFailure]

theorem rawScoreTraceFailure_append_iff (prior : Measure E) [IsProbabilityMeasure prior]
    (threshold : Oracle.ScoreEvaluation (ι := ι)→ℝ) (a b : List (ScoreEvent ι)) :
    rawScoreTraceFailure prior threshold (a++b)↔
      rawScoreTraceFailure prior threshold a∨rawScoreTraceFailure prior threshold b := by simp only [rawScoreTraceFailure,List.mem_append,or_and_right,exists_or]

theorem not_rawScoreTraceFailure_iff (prior : Measure E) [IsProbabilityMeasure prior]
    (threshold : Oracle.ScoreEvaluation (ι := ι)→ℝ) (trace : List (ScoreEvent ι)) :
    ¬rawScoreTraceFailure prior threshold trace↔
      ∀ e∈trace,scoreEventNormalizedError prior e≤threshold e.1 := by simp only [rawScoreTraceFailure,not_exists,not_and,not_lt]

theorem rawScoreTraceFailure_run_bind_iff (prior : Measure E) [IsProbabilityMeasure prior]
    (threshold : Oracle.ScoreEvaluation (ι := ι)→ℝ)
    (score : ℝ→E→E) (p : ScoreProgram ι X) (next : X→ScoreProgram ι Y) :
    rawScoreTraceFailure prior threshold (ScoreProgram.run score (p.bind next)).2↔
      rawScoreTraceFailure prior threshold (ScoreProgram.run score p).2∨
      rawScoreTraceFailure prior threshold (ScoreProgram.run score (next (ScoreProgram.run score p).1)).2 := by
  rw [ScoreProgram.run_bind]
  exact rawScoreTraceFailure_append_iff prior threshold _ _

theorem rawScoreTraceFailure_run_map_iff (prior : Measure E) [IsProbabilityMeasure prior]
    (threshold : Oracle.ScoreEvaluation (ι := ι)→ℝ)
    (score : ℝ→E→E) (p : ScoreProgram ι X) (f : X→Y) :
    rawScoreTraceFailure prior threshold (ScoreProgram.run score (p.map f)).2↔
      rawScoreTraceFailure prior threshold (ScoreProgram.run score p).2 := by rw [ScoreProgram.run_map]

theorem not_rawScoreTraceFailure_run_iff (prior : Measure E) [IsProbabilityMeasure prior]
    (threshold : Oracle.ScoreEvaluation (ι := ι)→ℝ) (score : ℝ→E→E) (p : ScoreProgram ι X) :
    ¬rawScoreTraceFailure prior threshold (ScoreProgram.run score p).2↔
      ∀ e∈(ScoreProgram.run score p).2,
        ‖Oracle.normalizedField score e.1.time e.1.point-Channel.posteriorMean prior e.1.time e.1.point‖≤threshold e.1 := by
  rw [not_rawScoreTraceFailure_iff]
  constructor
  · intro h e he
    rw [← scoreEventNormalizedError_run_eq prior score p e he]
    exact h e he
  · intro h e he
    rw [scoreEventNormalizedError_run_eq prior score p e he]
    exact h e he

end SqrtDiffusion.Algorithm.Execution
