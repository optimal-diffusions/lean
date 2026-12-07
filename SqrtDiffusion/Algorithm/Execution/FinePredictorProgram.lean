import SqrtDiffusion.Algorithm.Execution.FineStoredCurve

/-! # Literal cached direct fine-predictor program

The builder has no score argument. Each round reads the entire previous stored
curve, queries indices 1,...,J-1, inserts the cached zero, and only then replaces
the stored curve. No test, startup, corrector, or conditional return is inserted.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)

def fineNode (j : Fin (J - 1)) : ℝ := lobattoNode J hJ s (s + h) (fineFreshIndex hJ j)

def fineNodeQuery (previous : FineStored J ι) (j : Fin (J - 1)) :
    Oracle.ScoreEvaluation (ι := ι) :=
  ⟨fineNode hJ s h j, fineStoredEval hJ s h z m previous (fineNode hJ s h j)⟩

def fineRoundProgram (previous : FineStored J ι) : ScoreProgram ι (FineStored J ι) :=
  (ScoreProgram.sequence (J - 1) fun j =>
    (normalizedAsk (fineNodeQuery hJ s h z m previous j)).map
      (fun value => value - Real.exp (fineNode hJ s h j - s) • m)).map
        (fun values => some (fillFineNodes values))

/-- Run exactly K updates, with the previous round completed before the next. -/
def fineIterationsProgram : ℕ → ScoreProgram ι (FineStored J ι)
  | 0 => .done none
  | K + 1 => (fineIterationsProgram K).bind (fineRoundProgram hJ s h z m)

/-- One initial cache call, followed by K rounds; the source fixes K=J. -/
def finePredictorProgram (K : ℕ) : ScoreProgram ι (E × FineStored J ι) :=
  (normalizedAsk (⟨s, z⟩ : Oracle.ScoreEvaluation (ι := ι))).bind fun cache =>
    (fineIterationsProgram hJ s h z cache K).map (fun stored => (cache, stored))

theorem fineRoundProgram_exactCalls (previous : FineStored J ι) :
    ExactCalls (J - 1) (fineRoundProgram hJ s h z m previous) := by
  have ht := exactCalls_sequence (J - 1) 1
    (fun j => (normalizedAsk (fineNodeQuery hJ s h z m previous j)).map
      (fun value => value - Real.exp (fineNode hJ s h j - s) • m))
    (fun j => (normalizedAsk_exactCalls _).map _)
  simpa [fineRoundProgram] using ht.map (fun values => some (fillFineNodes values))

theorem fineIterationsProgram_exactCalls (K : ℕ) :
    ExactCalls (K * (J - 1)) (fineIterationsProgram hJ s h z m K) := by
  induction K with
  | zero => simpa [fineIterationsProgram] using (ExactCalls.done (none : FineStored J ι))
  | succ K ih =>
    simpa [fineIterationsProgram, Nat.add_mul] using
      ih.bind (fineRoundProgram hJ s h z m) (fineRoundProgram_exactCalls hJ s h z m)

theorem finePredictorProgram_exactCalls (K : ℕ) :
    ExactCalls (1 + K * (J - 1)) (finePredictorProgram hJ s h z K) :=
  (normalizedAsk_exactCalls _).bind _ fun cache =>
    (fineIterationsProgram_exactCalls hJ s h z cache K).map _

theorem finePredictorProgram_run_length (K : ℕ) (score : ℝ → E → E) :
    (ScoreProgram.run score (finePredictorProgram hJ s h z K)).2.length = 1 + K * (J - 1) :=
  (finePredictorProgram_exactCalls hJ s h z K).run_length score

theorem finePredictorProgram_prefix_bound (K : ℕ)
    {trace : List (ScoreEvent ι)} {tail : ScoreProgram ι (E × FineStored J ι)}
    (hr : Prefix (finePredictorProgram hJ s h z K) trace tail) : trace.length ≤ 1 + K * (J - 1) :=
  (finePredictorProgram_exactCalls hJ s h z K).prefix_length_le hr

end SqrtDiffusion.Algorithm.Execution
