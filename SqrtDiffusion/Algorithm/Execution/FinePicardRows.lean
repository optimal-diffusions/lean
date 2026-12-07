import SqrtDiffusion.Algorithm.Execution.FiniteListRectangularRows
import SqrtDiffusion.Algorithm.Execution.FineEulerRecord
import SqrtDiffusion.Algorithm.Execution.CanonicalPicardPerturbation

/-! # Every executed fine row in the complete returned record -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] {J : ℕ}

def finePicardRow (k : ℕ) (r : FineEulerRecord H J ι) : List (ScoreEvent ι) :=
  (r.2.2.drop (1+k*(J-1))).take (J-1)

/-- A total reader; the actual-event theorem requires k<K. -/
def finePicardRawEvent (k : ℕ) (j : Fin (J-1)) (r : FineEulerRecord H J ι) : ScoreEvent ι :=
  r.2.2[1+k*(J-1)+j.val]?.getD (⟨0,0⟩,0)

def finePicardRowEvents (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) : List (ScoreEvent ι) :=
  List.ofFn fun j : Fin (J-1) => scoreEvent score
    (finePicardQuery hJ s h z (Oracle.normalizedField score s z) score k j)

variable (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem finePredictor_trace_rows (K : ℕ) :
    (run score (finePredictorProgram hJ s h z K)).2 =
      scoreEvent score (⟨s,z⟩ : Oracle.ScoreEvaluation (ι := ι)) ::
        (List.ofFn fun k : Fin K => finePicardRowEvents hJ s h z score k).flatten := by
  simpa only [finePicardRowEvents, scoreEvent, Oracle.ScoreEvaluation.variance, Oracle.ScoreEvaluation.physicalPoint] using run_finePredictor_trace hJ s h z score K

theorem finePicardRow_actual (K : ℕ) (k : Fin K) (w : H) :
    finePicardRow k.val (w, run score (finePredictorProgram hJ s h z K)) =
      finePicardRowEvents hJ s h z score k := by
  unfold finePicardRow
  rw [finePredictor_trace_rows]
  rw [← List.drop_drop]
  simp only [List.drop_succ_cons, List.drop_zero]
  exact finiteList_rectangular_row _ k

theorem finePicardRow_absent (K k : ℕ) (hk : K ≤ k) (w : H) :
    finePicardRow k (w, run score (finePredictorProgram hJ s h z K)) = [] := by
  unfold finePicardRow
  rw [finePredictor_trace_rows, ← List.drop_drop]
  simp only [List.drop_succ_cons, List.drop_zero]
  exact finiteList_rectangular_row_absent _ hk

theorem finePicardRow_length (K : ℕ) (k : Fin K) (w : H) :
    (finePicardRow k.val (w, run score (finePredictorProgram hJ s h z K))).length = J-1 := by
  rw [finePicardRow_actual]
  exact List.length_ofFn

theorem finePicardRow_raw_slot (K : ℕ) (k : Fin K) (j : Fin (J-1)) :
    ((run score (finePredictorProgram hJ s h z K)).2)[1+k.val*(J-1)+j.val]? =
      some (scoreEvent score (finePicardQuery hJ s h z
        (Oracle.normalizedField score s z) score k j)) := by
  rw [finePredictor_trace_rows]
  have he : 1+k.val*(J-1)+j.val = (k.val*(J-1)+j.val)+1 := by omega
  rw [he, List.getElem?_cons_succ]
  exact finiteList_rowMajor_slot _ k j

theorem finePicardRawEvent_actual (K : ℕ) (k : Fin K) (j : Fin (J-1)) (w : H) :
    finePicardRawEvent k j (w, run score (finePredictorProgram hJ s h z K)) =
      scoreEvent score (finePicardQuery hJ s h z
        (Oracle.normalizedField score s z) score k j) := by
  unfold finePicardRawEvent
  rw [finePicardRow_raw_slot]
  rfl

theorem finePicardRows_recover (K : ℕ) (w : H) :
    (List.ofFn fun k : Fin K =>
      finePicardRow k (w, run score (finePredictorProgram hJ s h z K))).flatten =
        (run score (finePredictorProgram hJ s h z K)).2.drop 1 := by
  simp only [finePicardRow_actual]
  rw [finePredictor_trace_rows]
  rfl

theorem finePicardRows_length (K : ℕ) (w : H) :
    (List.ofFn fun k : Fin K =>
      finePicardRow k (w, run score (finePredictorProgram hJ s h z K))).flatten.length =
        K*(J-1) := by
  simp only [finePicardRow_actual, finePicardRowEvents]
  exact finiteList_rectangular_length _

section Measurable
variable [MeasurableSpace H]
omit [Fintype ι] in
theorem measurable_finePicardRow (k : ℕ) :
    Measurable (finePicardRow (H := H) (J := J) (ι := ι) k) :=
  (measurable_finiteList_take (J-1)).comp
    ((measurable_finiteList_drop (1+k*(J-1))).comp measurable_snd.snd)

omit [Fintype ι] in
theorem measurable_finePicardRawEvent (k : ℕ) (j : Fin (J-1)) :
    Measurable (finePicardRawEvent (H := H) (ι := ι) k j) :=
  (measurable_finiteList_getD (1+k*(J-1)+j.val) ((⟨0,0⟩,0) : ScoreEvent ι)).comp measurable_snd.snd
end Measurable

end SqrtDiffusion.Algorithm.Execution
