import SqrtDiffusion.Algorithm.Execution.DispatchFalseData

/-! # Exact counts and measurable positive-count events in the retained ledger -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory Execution
open scoped Classical
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
local notation "E" => ExactControllerValue data
local notation "D" => DispatchAttempt schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1

@[simp] theorem dispatchFalseCount_nil (z : E) :
    dispatchFalseCount schedule shift hx0 hx1 prior z [] = 0 := rfl

@[simp] theorem dispatchCoarseCount_nil : dispatchCoarseCount schedule shift hx0 hx1 [] = 0 := rfl

theorem dispatchFalseCount_cons (z : E) (a : D) (rs : List D) :
    dispatchFalseCount schedule shift hx0 hx1 prior z (a :: rs) =
      (if dispatchAttemptFalse schedule shift hx0 hx1 prior z a then 1 else 0) +
        dispatchFalseCount schedule shift hx0 hx1 prior z rs := by
  classical
  simp only [dispatchFalseCount, List.map_cons, List.sum_cons]

theorem dispatchCoarseCount_cons (a : D) (rs : List D) :
    dispatchCoarseCount schedule shift hx0 hx1 (a :: rs) =
      dispatchAttemptCoarse schedule shift hx0 hx1 a + dispatchCoarseCount schedule shift hx0 hx1 rs := by
  simp only [dispatchCoarseCount, List.map_cons, List.sum_cons]

theorem dispatchFalseCount_le_coarseCount (z : E) (rs : List D) :
    dispatchFalseCount schedule shift hx0 hx1 prior z rs ≤ dispatchCoarseCount schedule shift hx0 hx1 rs := by
  classical
  induction rs with
  | nil => exact le_rfl
  | cons a rs ih =>
    rw [dispatchFalseCount_cons, dispatchCoarseCount_cons]
    cases a with
    | fine => simpa [dispatchAttemptFalse, dispatchAttemptCoarse] using ih
    | coarse =>
      simp only [dispatchAttemptCoarse]
      split_ifs <;> omega

theorem dispatchCoarseCount_le_length (rs : List D) : dispatchCoarseCount schedule shift hx0 hx1 rs ≤ rs.length := by
  induction rs with
  | nil => exact le_rfl
  | cons a rs ih =>
    rw [dispatchCoarseCount_cons, List.length_cons]
    cases a <;> simp only [dispatchAttemptCoarse] <;> omega

theorem dispatchFalseCount_pos_iff (z : E) (rs : List D) :
    0 < dispatchFalseCount schedule shift hx0 hx1 prior z rs ↔
      ∃ a ∈ rs, dispatchAttemptFalse schedule shift hx0 hx1 prior z a := by
  classical
  induction rs with
  | nil => simp
  | cons a rs ih =>
    rw [dispatchFalseCount_cons, Nat.add_pos_iff_pos_or_pos, ih]
    by_cases ha : dispatchAttemptFalse schedule shift hx0 hx1 prior z a <;> simp [ha]

theorem measurableSet_dispatchFalseCount_pos :
    MeasurableSet {q : E × List D | 0 < dispatchFalseCount schedule shift hx0 hx1 prior q.1 q.2} :=
  measurableSet_lt measurable_const (measurable_dispatchFalseCount schedule shift hx0 hx1 prior)

theorem measurableSet_dispatchRecordFalseCount_pos :
    MeasurableSet {r : R | 0 < dispatchRecordFalseCount schedule shift hx0 hx1 prior r} :=
  measurableSet_lt measurable_const (measurable_dispatchRecordFalseCount schedule shift hx0 hx1 prior)

/-- This is the count on the actual complete output, with no auxiliary copy of z. -/
theorem initialDispatchRun_falseCount (Cstar : ℝ) (N : ℕ)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (q : E × DispatchSeedTape schedule shift hx0 hx1) :
    dispatchRecordFalseCount schedule shift hx0 hx1 prior (initialDispatchRun schedule shift hx0 hx1 Cstar N score q) =
      dispatchFalseCount schedule shift hx0 hx1 prior q.1
        (initialDispatchRun schedule shift hx0 hx1 Cstar N score q).1.2 := by
  rw [dispatchRecordFalseCount, initialDispatchRun_recover]

end SqrtDiffusion.Algorithm
