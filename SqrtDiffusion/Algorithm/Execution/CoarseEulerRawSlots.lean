import SqrtDiffusion.Algorithm.Execution.CoarseEulerRecord

/-! # Literal first-round raw offsets and canonical Euler points

The total reader's execution identity is restricted to an actual ready prefix.
Every i,j slot is retained even if another slot has the same numerical event. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}

def coarseFirstRawEvent (i j : Fin J) (r : CoarseEulerRecord H J ι) : ScoreEvent ι :=
  r.2.2[2+2*J+i.val*J+j.val]?.getD (⟨0,0⟩,0)

omit [Fintype ι] in
theorem measurable_coarseFirstRawEvent (i j : Fin J) :
    Measurable (coarseFirstRawEvent (H := H) (ι := ι) i j) :=
  (measurable_finiteList_getD (2+2*J+i.val*J+j.val) ((⟨0,0⟩,0) : ScoreEvent ι)).comp measurable_snd.snd

variable (hJ : 2 ≤ J) (s h Cstar eps L ell : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

omit [MeasurableSpace H] in
theorem coarseFirst_raw_slot (w : H)
    (hr : (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.1.isReady = true)
    (i j : Fin J) :
    ((coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.2)[2+2*J+i.val*J+j.val]? =
      some (scoreEvent score (coarseNodeQuery hJ s h (z w)
        (Oracle.normalizedField score s (z w)) none i j)) := by
  have hi : i.val*J+j.val < J^2 := by
    calc
      _ < (i.val+1)*J := by simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_lt_add_left j.isLt (i.val*J)
      _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_right J i.isLt
  have he := congrArg (fun es : List (ScoreEvent ι) => es[i.val*J+j.val]?)
    (coarseFirstRow_ready hJ s h Cstar eps L ell score z g0 g1 gs w hr)
  rw [coarseFirstRow, ite_eq_left hr, List.getElem?_take_of_lt hi, List.getElem?_drop] at he
  rw [coarseRoundEvents, finiteList_rowMajor_slot] at he
  simpa only [Nat.add_assoc] using he

omit [MeasurableSpace H] in
theorem coarseFirstRawEvent_ready (w : H)
    (hr : (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.1.isReady = true)
    (i j : Fin J) :
    coarseFirstRawEvent i j (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      scoreEvent score (coarseNodeQuery hJ s h (z w) (Oracle.normalizedField score s (z w)) none i j) := by
  rw [coarseFirstRawEvent, coarseFirst_raw_slot hJ s h Cstar eps L ell score z g0 g1 gs w hr]
  rfl

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

omit [MeasurableSpace H] in
theorem coarseFirstRawEvent_point (w : H)
    (hr : (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w).2.1.1.isReady = true)
    (i j : Fin J) :
    (coarseFirstRawEvent i j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)).1.point =
      Posterior.eulerMap prior s (coarseNode hJ s h i j-s) (z w) := by
  rw [coarseFirstRawEvent_ready hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs w hr]
  simp only [scoreEvent, coarseNodeQuery, coarseStoredEval_none, normalizedField_exactVarianceScore]
  rfl

omit [MeasurableSpace H] in
theorem coarseFirstRawEvent_time (w : H)
    (hr : (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w).2.1.1.isReady = true)
    (i j : Fin J) :
    (coarseFirstRawEvent i j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)).1.time =
      coarseNode hJ s h i j := by
  rw [coarseFirstRawEvent_ready hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs w hr]
  rfl

omit [Fintype ι] in
theorem measurable_coarseFirstPoint (i j : Fin J) :
    Measurable (fun r : CoarseEulerRecord H J ι => (coarseFirstRawEvent i j r).1.point) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time,q.point)) := comap_measurable _
  exact (hq.comp (measurable_coarseFirstRawEvent i j).fst).snd

omit [Fintype ι] in
theorem measurable_coarseFirstTime (i j : Fin J) :
    Measurable (fun r : CoarseEulerRecord H J ι => (coarseFirstRawEvent i j r).1.time) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time,q.point)) := comap_measurable _
  exact (hq.comp (measurable_coarseFirstRawEvent i j).fst).fst

end SqrtDiffusion.Algorithm.Execution
