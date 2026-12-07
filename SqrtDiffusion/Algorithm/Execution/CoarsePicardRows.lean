import SqrtDiffusion.Algorithm.Execution.CoarsePicardRowTrace
import SqrtDiffusion.Algorithm.Execution.CoarseEulerRawSlots

/-! # Observed coarse rows and raw readers, guarded by actual reaching -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] {J : ℕ}

def coarsePicardRecords (r : CoarseEulerRecord H J ι) : List (CoarseRoundRecord J ι) :=
  r.2.1.2.2.2.2

def coarsePicardReach (k : ℕ) (r : CoarseEulerRecord H J ι) : Prop :=
  k < (coarsePicardRecords r).length

def coarsePicardRow (k : ℕ) (r : CoarseEulerRecord H J ι) : List (ScoreEvent ι) :=
  if k < (coarsePicardRecords r).length then
    (r.2.2.drop (2+2*J+k*coarseRoundAllowance J)).take (J^2) else []

/-- Total reader; only a reached row has an actual-event guarantee. -/
def coarsePicardRawEvent (k : ℕ) (i j : Fin J) (r : CoarseEulerRecord H J ι) : ScoreEvent ι :=
  r.2.2[2+2*J+k*coarseRoundAllowance J+i.val*J+j.val]?.getD (⟨0,0⟩,0)

omit [Fintype ι] in
theorem coarsePicardRow_absent (k : ℕ) (r : CoarseEulerRecord H J ι)
    (hk : ¬ coarsePicardReach k r) : coarsePicardRow k r = [] := ite_eq_right hk

omit [Fintype ι] in
theorem coarsePicardRow_length_le (k : ℕ) (r : CoarseEulerRecord H J ι) :
    (coarsePicardRow k r).length ≤ J^2 := by
  unfold coarsePicardRow
  split
  · exact List.length_take_le _ _
  · simp

section Measurable
variable [MeasurableSpace H]
omit [Fintype ι] in
theorem measurable_coarsePicardRecords :
    Measurable (coarsePicardRecords (H := H) (J := J) (ι := ι)) :=
  measurable_snd.fst.snd.snd.snd.snd

omit [Fintype ι] in
theorem measurableSet_coarsePicardReach (k : ℕ) :
    MeasurableSet {r : CoarseEulerRecord H J ι | coarsePicardReach k r} :=
  (measurable_finiteList_length.comp measurable_coarsePicardRecords)
    (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | k<n})

omit [Fintype ι] in
theorem measurable_coarsePicardRow (k : ℕ) :
    Measurable (coarsePicardRow (H := H) (J := J) (ι := ι) k) :=
  ((measurable_finiteList_take (J^2)).comp
    ((measurable_finiteList_drop (2+2*J+k*coarseRoundAllowance J)).comp measurable_snd.snd)).ite
      (measurableSet_coarsePicardReach k) measurable_const

omit [Fintype ι] in
theorem measurable_coarsePicardRawEvent (k : ℕ) (i j : Fin J) :
    Measurable (coarsePicardRawEvent (H := H) (ι := ι) k i j) :=
  (measurable_finiteList_getD (2+2*J+k*coarseRoundAllowance J+i.val*J+j.val)
    ((⟨0,0⟩,0) : ScoreEvent ι)).comp measurable_snd.snd
end Measurable

variable (hJ : 2 ≤ J) (s h Cstar eps L ell : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

theorem coarsePicardReach_actual_iff (k : ℕ) (w : H) :
    coarsePicardReach k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) ↔
      k < J ∧ (run score (coarsePrefixProgram s h (z w) eps L ell J (g0 w) (g1 w))).1.isReady = true ∧
        ∀ i : Fin J, i.val < k →
          (coarsePotentialRoundRecord hJ s h Cstar (z w) (Oracle.normalizedField score s (z w))
            eps L score (gs w) none i).2.1 = true :=
  coarsePrecorrector_row_reached_iff hJ s h Cstar (z w) eps L score ell (g0 w) (g1 w) (gs w) k

theorem coarsePicardRow_actual (k : ℕ) (w : H)
    (hk : coarsePicardReach k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)) :
    coarsePicardRow k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      coarseRoundEvents hJ s h (z w) (Oracle.normalizedField score s (z w)) score
        (coarseStoredRecurrence hJ s h (z w) (Oracle.normalizedField score s (z w)) score k) := by
  rw [coarsePicardRow, ite_eq_left (show k < (coarsePicardRecords _).length from hk)]
  exact coarsePrecorrector_row_slice hJ s h Cstar (z w) eps L score ell (g0 w) (g1 w) (gs w) k hk

theorem coarsePicardRow_length (k : ℕ) (w : H)
    (hk : coarsePicardReach k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)) :
    (coarsePicardRow k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)).length = J^2 := by
  rw [coarsePicardRow_actual hJ s h Cstar eps L ell score z g0 g1 gs k w hk, coarseRoundEvents_length]

theorem coarsePicardRow_raw_slot (k : ℕ) (w : H)
    (hk : coarsePicardReach k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))
    (i j : Fin J) :
    ((coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.2)[2+2*J+k*coarseRoundAllowance J+i.val*J+j.val]? =
      some (scoreEvent score (coarseNodeQuery hJ s h (z w) (Oracle.normalizedField score s (z w))
        (coarseStoredRecurrence hJ s h (z w) (Oracle.normalizedField score s (z w)) score k) i j)) := by
  have hij : i.val*J+j.val < J^2 := by
    calc
      _ < (i.val+1)*J := by simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_lt_add_left j.isLt (i.val*J)
      _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_right J i.isLt
  have he := congrArg (fun es : List (ScoreEvent ι) => es[i.val*J+j.val]?)
    (coarsePicardRow_actual hJ s h Cstar eps L ell score z g0 g1 gs k w hk)
  rw [coarsePicardRow, ite_eq_left (show k < (coarsePicardRecords _).length from hk), List.getElem?_take_of_lt hij, List.getElem?_drop] at he
  rw [coarseRoundEvents, finiteList_rowMajor_slot] at he
  simpa only [Nat.add_assoc] using he

theorem coarsePicardRawEvent_actual (k : ℕ) (w : H)
    (hk : coarsePicardReach k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))
    (i j : Fin J) :
    coarsePicardRawEvent k i j (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      scoreEvent score (coarseNodeQuery hJ s h (z w) (Oracle.normalizedField score s (z w))
        (coarseStoredRecurrence hJ s h (z w) (Oracle.normalizedField score s (z w)) score k) i j) := by
  rw [coarsePicardRawEvent, coarsePicardRow_raw_slot hJ s h Cstar eps L ell score z g0 g1 gs k w hk]
  rfl

theorem coarsePicardRows_length (w : H) :
    let r := coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w
    (List.ofFn fun k : Fin (coarsePicardRecords r).length => coarsePicardRow k r).flatten.length =
      (coarsePicardRecords r).length*J^2 := by
  dsimp only
  simp only [List.length_flatten, List.map_ofFn, Function.comp_def]
  have he : (fun k : Fin (coarsePicardRecords
      (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)).length =>
      (coarsePicardRow k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)).length) =
      fun _ => J^2 := funext fun k => coarsePicardRow_length hJ s h Cstar eps L ell score z g0 g1 gs k w k.isLt
  rw [he]
  simp

end SqrtDiffusion.Algorithm.Execution
