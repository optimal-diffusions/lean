import SqrtDiffusion.Algorithm.Execution.EulerLookaheadConsequences
import SqrtDiffusion.Algorithm.Execution.FinePredictorMeasurable
import SqrtDiffusion.Algorithm.Execution.FinePredictorDomain
import SqrtDiffusion.Algorithm.Execution.FiniteListSlices

/-! # Complete fine-predictor records and the actual first query row

The final K-round array and every raw answer remain in the record. Only the
observed row after the cache is selected; K=0 has no such executed row. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}

abbrev FineEulerRecord (H : Type*) (J : ℕ) (ι : Type*) :=
  H × (EuclideanSpace ℝ ι × FineStored J ι) × List (ScoreEvent ι)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h : ℝ) (K : ℕ) (z : H → EuclideanSpace ℝ ι)

def fineEulerRecord (w : H) : FineEulerRecord H J ι :=
  (w, run (exactVarianceScore prior) (finePredictorProgram hJ s h (z w) K))

theorem measurable_fineEulerRecord (hz : Measurable z) :
    Measurable (fineEulerRecord prior hJ s h K z) :=
  measurable_id.prodMk ((measurable_finePredictor_run hJ s h (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) K).comp hz)

omit [MeasurableSpace H] in
theorem fineEulerRecord_recover (w : H) : (fineEulerRecord prior hJ s h K z w).1 = w := rfl

omit [MeasurableSpace H] in
theorem fineEulerRecord_cache (w : H) :
    (fineEulerRecord prior hJ s h K z w).2.1.1 = Channel.posteriorMean prior s (z w) := by
  change (run (exactVarianceScore prior) (finePredictorProgram hJ s h (z w) K)).1.1 = _
  rw [run_finePredictor_cache, normalizedField_exactVarianceScore]

/-- The actual first row, read from the full raw trace. -/
def fineFirstRow (r : FineEulerRecord H J ι) : List (ScoreEvent ι) :=
  (r.2.2.drop 1).take (J - 1)

/-- Total slot reader. Its execution identity requires K≥1. -/
def fineFirstRawEvent (j : Fin (J - 1)) (r : FineEulerRecord H J ι) : ScoreEvent ι :=
  r.2.2[1 + j.val]?.getD (⟨0, 0⟩, 0)

omit [Fintype ι] in
theorem measurable_fineFirstRawEvent (j : Fin (J - 1)) :
    Measurable (fineFirstRawEvent (H := H) (ι := ι) j) :=
  (measurable_finiteList_getD (1 + j.val) ((⟨0, 0⟩, 0) : ScoreEvent ι)).comp measurable_snd.snd

omit [MeasurableSpace H] in
theorem fineFirstRow_zero (w : H) :
    fineFirstRow (fineEulerRecord prior hJ s h 0 z w) = [] := by
  simp only [fineFirstRow, fineEulerRecord, run_finePredictor_trace, List.ofFn_zero,
    List.flatten_nil, List.drop_succ_cons, List.drop_zero, List.take_nil]

omit [MeasurableSpace H] in
theorem fineFirstRow_succ (w : H) :
    fineFirstRow (fineEulerRecord prior hJ s h (K + 1) z w) =
      List.ofFn (fun j : Fin (J - 1) => scoreEvent (exactVarianceScore prior)
        (finePicardQuery hJ s h (z w) (Oracle.normalizedField (exactVarianceScore prior) s (z w))
          (exactVarianceScore prior) 0 j)) := by
  simp only [fineFirstRow, fineEulerRecord, run_finePredictor_trace,
    List.drop_succ_cons, List.drop_zero, List.ofFn_succ, List.flatten_cons]
  simpa only [List.length_ofFn, Fin.val_zero, scoreEvent] using (List.take_append_length (l₁ := List.ofFn
    (fun j : Fin (J - 1) => scoreEvent (exactVarianceScore prior)
      (finePicardQuery hJ s h (z w) (Oracle.normalizedField (exactVarianceScore prior) s (z w))
        (exactVarianceScore prior) 0 j))))

omit [MeasurableSpace H] in
theorem fineFirstRawEvent_succ (w : H) (j : Fin (J - 1)) :
    fineFirstRawEvent j (fineEulerRecord prior hJ s h (K + 1) z w) =
      scoreEvent (exactVarianceScore prior)
        (finePicardQuery hJ s h (z w) (Oracle.normalizedField (exactVarianceScore prior) s (z w))
          (exactVarianceScore prior) 0 j) := by
  simp only [fineFirstRawEvent, fineEulerRecord, run_finePredictor_trace,
    List.ofFn_succ, List.flatten_cons, Nat.add_comm 1 j.val, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp [scoreEvent]

omit [MeasurableSpace H] in
theorem fineFirstRawEvent_point (w : H) (j : Fin (J - 1)) :
    (fineFirstRawEvent j (fineEulerRecord prior hJ s h (K + 1) z w)).1.point =
      Posterior.eulerMap prior s (fineNode hJ s h j - s) (z w) := by
  rw [fineFirstRawEvent_succ]
  simp only [scoreEvent, finePicardQuery, Predictor.directFinePicard,
    Predictor.directEulerCurve, normalizedField_exactVarianceScore, Posterior.eulerMap]

omit [MeasurableSpace H] in
theorem fineFirstRawEvent_time (w : H) (j : Fin (J - 1)) :
    (fineFirstRawEvent j (fineEulerRecord prior hJ s h (K + 1) z w)).1.time = fineNode hJ s h j := by
  rw [fineFirstRawEvent_succ]
  rfl


omit [Fintype ι] in
theorem measurable_fineFirstRow : Measurable (fineFirstRow (H := H) (J := J) (ι := ι)) :=
  (measurable_finiteList_take (J - 1)).comp ((measurable_finiteList_drop 1).comp measurable_snd.snd)

omit [MeasurableSpace H] [Fintype ι] in
theorem fineFirstRow_length_le (r : FineEulerRecord H J ι) : (fineFirstRow r).length ≤ J - 1 :=
  List.length_take_le _ _

omit [MeasurableSpace H] in
theorem fineFirstRow_length_succ (w : H) :
    (fineFirstRow (fineEulerRecord prior hJ s h (K + 1) z w)).length = J - 1 := by
  rw [fineFirstRow_succ, List.length_ofFn]

omit [MeasurableSpace H] in
theorem fineEulerRecord_raw_firstRow (w : H) (j : Fin (J - 1)) :
    ((fineEulerRecord prior hJ s h (K + 1) z w).2.2)[1 + j.val]? =
      some (scoreEvent (exactVarianceScore prior)
        (finePicardQuery hJ s h (z w) (Oracle.normalizedField (exactVarianceScore prior) s (z w))
          (exactVarianceScore prior) 0 j)) := by
  simp only [fineEulerRecord, run_finePredictor_trace, List.ofFn_succ, List.flatten_cons,
    Nat.add_comm 1 j.val, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp [scoreEvent]


omit [Fintype ι] in
theorem measurable_fineFirstPoint (j : Fin (J - 1)) :
    Measurable (fun r : FineEulerRecord H J ι => (fineFirstRawEvent j r).1.point) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time, q.point)) :=
    comap_measurable _
  exact (hq.comp (measurable_fineFirstRawEvent j).fst).snd

omit [Fintype ι] in
theorem measurable_fineFirstTime (j : Fin (J - 1)) :
    Measurable (fun r : FineEulerRecord H J ι => (fineFirstRawEvent j r).1.time) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time, q.point)) :=
    comap_measurable _
  exact (hq.comp (measurable_fineFirstRawEvent j).fst).fst

end SqrtDiffusion.Algorithm.Execution
