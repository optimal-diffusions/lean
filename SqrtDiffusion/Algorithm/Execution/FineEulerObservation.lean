import SqrtDiffusion.Algorithm.Execution.FineEulerRetention
import SqrtDiffusion.Algorithm.Execution.NatCountMeasureBounds

/-! # Genuine nominal moment badness on actual observed raw entries

Each entry is tested at its own stored normalized time and point. The count
preserves repeated entries and does not count a fine acceptance flag. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal Classical
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def NominalScoreBad (D : ℝ) (e : ScoreEvent ι) : Prop :=
  NominalMomentBad prior e.1.time e.1.point D

theorem measurableSet_nominalScoreBad (D : ℝ) : MeasurableSet {e | NominalScoreBad prior D e} := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time, q.point)) := comap_measurable _
  exact measurableSet_nominalMomentBad_history prior (fun e : ScoreEvent ι => e.1.time)
    (fun e => e.1.point) (fun _ => D) (hq.comp measurable_fst).fst
    (hq.comp measurable_fst).snd measurable_const

theorem nominalScore_good_certificate (D : ℝ) (e : ScoreEvent ι)
    (he : ¬NominalScoreBad prior D e) :
    Posterior.PosteriorExpMoment prior e.1.time e.1.point (1 / 32) D :=
  (nominalMoment_good_iff prior _ _ _).mp he

def nominalScoreCount (D : ℝ) (es : List (ScoreEvent ι)) : ℕ :=
  (es.map fun e => if NominalScoreBad prior D e then 1 else 0).sum

@[simp] theorem nominalScoreCount_nil (D : ℝ) : nominalScoreCount prior D [] = 0 := rfl
@[simp] theorem nominalScoreCount_cons (D : ℝ) (e : ScoreEvent ι) (es : List (ScoreEvent ι)) :
    nominalScoreCount prior D (e :: es) =
      (if NominalScoreBad prior D e then 1 else 0) + nominalScoreCount prior D es := rfl

theorem nominalScoreCount_le_length (D : ℝ) (es : List (ScoreEvent ι)) :
    nominalScoreCount prior D es ≤ es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [nominalScoreCount_cons]; split_ifs <;> simp only [List.length_cons] <;> omega

theorem nominalScoreCount_pos_iff (D : ℝ) (es : List (ScoreEvent ι)) :
    0 < nominalScoreCount prior D es ↔ ∃ e ∈ es, NominalScoreBad prior D e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [nominalScoreCount_cons, Nat.add_pos_iff_pos_or_pos, ih]
    by_cases he : NominalScoreBad prior D e <;> simp [he]

theorem nominalScoreCount_ofFn (D : ℝ) {n : ℕ} (es : Fin n → ScoreEvent ι) :
    nominalScoreCount prior D (List.ofFn es) =
      ∑ i : Fin n, if NominalScoreBad prior D (es i) then 1 else 0 := by
  simp [nominalScoreCount, List.map_ofFn, List.sum_ofFn]

theorem measurable_nominalScoreCount (D : ℝ) : Measurable (nominalScoreCount prior D) := by
  change Measurable (fun es : List (ScoreEvent ι) => (es.map fun e => if NominalScoreBad prior D e then 1 else 0).sum)
  apply measurable_from_finiteList
  intro n
  simp only [List.map_ofFn, List.sum_ofFn]
  apply Finset.measurable_sum
  intro i _
  have hi : Measurable (fun v : Fin n → ScoreEvent ι => v i) := measurable_pi_apply i
  have hb : MeasurableSet {v : Fin n → ScoreEvent ι | NominalScoreBad prior D (v i)} :=
    hi (measurableSet_nominalScoreBad prior D)
  exact measurable_const.ite hb measurable_const

variable {H : Type*} [MeasurableSpace H] {J : ℕ}

def fineFirstRowBadCount (D : ℝ) (r : FineEulerRecord H J ι) : ℕ :=
  nominalScoreCount prior D (fineFirstRow r)

theorem measurable_fineFirstRowBadCount (D : ℝ) :
    Measurable (fineFirstRowBadCount (H := H) (J := J) prior D) :=
  (measurable_nominalScoreCount prior D).comp measurable_fineFirstRow

omit [MeasurableSpace H] in
theorem fineFirstRowBadCount_le (D : ℝ) (r : FineEulerRecord H J ι) :
    fineFirstRowBadCount prior D r ≤ J - 1 :=
  (nominalScoreCount_le_length prior D _).trans (fineFirstRow_length_le r)

omit [MeasurableSpace H] in
theorem fineFirstRowBadCount_zero (hJ : 2 ≤ J) (s h D : ℝ) (z : H → EuclideanSpace ℝ ι) (w : H) :
    fineFirstRowBadCount prior D (fineEulerRecord prior hJ s h 0 z w) = 0 := by
  simp only [fineFirstRowBadCount, fineFirstRow_zero, nominalScoreCount_nil]

omit [MeasurableSpace H] in
theorem fineFirstRowBadCount_succ (hJ : 2 ≤ J) (s h D : ℝ) (K : ℕ)
    (z : H → EuclideanSpace ℝ ι) (w : H) :
    fineFirstRowBadCount prior D (fineEulerRecord prior hJ s h (K + 1) z w) =
      ∑ j : Fin (J - 1), if NominalScoreBad prior D
        (fineFirstRawEvent j (fineEulerRecord prior hJ s h (K + 1) z w)) then 1 else 0 := by
  simp only [fineFirstRowBadCount, fineFirstRow_succ, nominalScoreCount_ofFn, fineFirstRawEvent_succ]

omit [MeasurableSpace H] in
theorem nominalScoreBad_firstRow_iff (hJ : 2 ≤ J) (s h D : ℝ) (K : ℕ)
    (z : H → EuclideanSpace ℝ ι) (w : H) (j : Fin (J - 1)) :
    NominalScoreBad prior D (fineFirstRawEvent j (fineEulerRecord prior hJ s h (K + 1) z w)) ↔
      NominalMomentBad prior (fineNode hJ s h j)
        (Posterior.eulerMap prior s (fineNode hJ s h j - s) (z w)) D := by
  simp only [NominalScoreBad, fineFirstRawEvent_time, fineFirstRawEvent_point]

end SqrtDiffusion.Algorithm.Execution
