import SqrtDiffusion.Algorithm.Execution.DispatchFalseLocal

/-! # Nonnegative count integrals on the unchanged complete record space -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution
open scoped ENNReal Classical
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
local notation "E" => ExactControllerValue data
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "CP" => CoarsePreparedResult schedule.common.J (Fin data.d)
local notation "T" => List (ScoreEvent (Fin data.d))

def dispatchFalseExpectation (z : E) (ν : Measure R) : ℝ≥0∞ :=
  ∫⁻ r, (dispatchFalseCount schedule shift hx0 hx1 prior z r.1.2 : ℝ≥0∞) ∂ν

def dispatchCoarseExpectation (ν : Measure R) : ℝ≥0∞ :=
  ∫⁻ r, (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ≥0∞) ∂ν

theorem measurable_dispatchFalseIntegrand (z : E) :
    Measurable (fun r : R => (dispatchFalseCount schedule shift hx0 hx1 prior z r.1.2 : ℝ≥0∞)) := by
  have hi : Measurable (fun r : R => (z, r.1.2)) := measurable_const.prodMk (measurable_snd.comp measurable_fst)
  have hc : Measurable (fun r : R => dispatchFalseCount schedule shift hx0 hx1 prior z r.1.2) := by
    simpa only [Function.comp_def] using (measurable_dispatchFalseCount schedule shift hx0 hx1 prior).comp hi
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hc

theorem measurable_dispatchCoarseIntegrand :
    Measurable (fun r : R => (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ≥0∞)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
    ((measurable_dispatchCoarseCount schedule shift hx0 hx1).comp (measurable_snd.comp measurable_fst))

theorem dispatchFalseExpectation_dirac (z : E) (r : R) :
    dispatchFalseExpectation schedule shift hx0 hx1 prior z (Measure.dirac r) =
      (dispatchFalseCount schedule shift hx0 hx1 prior z r.1.2 : ℝ≥0∞) := by
  exact lintegral_dirac' r (measurable_dispatchFalseIntegrand schedule shift hx0 hx1 prior z)

theorem dispatchCoarseExpectation_dirac (r : R) :
    dispatchCoarseExpectation schedule shift hx0 hx1 (Measure.dirac r) =
      (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ≥0∞) := by
  exact lintegral_dirac' r (measurable_dispatchCoarseIntegrand schedule shift hx0 hx1)

/-- Every retained bad coarse packet contributes exactly one, irrespective of how many tests were false. -/
theorem dispatchFalseExpectation_prepend (z : E) (a : C) (out : CP × T)
    (ν : Measure R) [IsProbabilityMeasure ν] :
    dispatchFalseExpectation schedule shift hx0 hx1 prior z
      (ν.map (dispatchPrependRecord schedule shift hx0 hx1 a out)) =
        (if dispatchAttemptFalse schedule shift hx0 hx1 prior z (.coarse a out.1) then 1 else 0) +
          dispatchFalseExpectation schedule shift hx0 hx1 prior z ν := by
  have hm : Measurable (dispatchPrependRecord schedule shift hx0 hx1 a out) :=
    measurable_dispatchPrependRecord a measurable_const measurable_id
  rw [dispatchFalseExpectation, lintegral_map (measurable_dispatchFalseIntegrand schedule shift hx0 hx1 prior z) hm]
  have he (r : R) : (dispatchFalseCount schedule shift hx0 hx1 prior z
      (dispatchPrependRecord schedule shift hx0 hx1 a out r).1.2 : ℝ≥0∞) =
      (if dispatchAttemptFalse schedule shift hx0 hx1 prior z (.coarse a out.1) then 1 else 0) +
        (dispatchFalseCount schedule shift hx0 hx1 prior z r.1.2 : ℝ≥0∞) := by
    change (dispatchFalseCount schedule shift hx0 hx1 prior z (.coarse a out.1 :: r.1.2) : ℝ≥0∞) = _
    rw [dispatchFalseCount_cons]
    split_ifs <;> simp
  simp_rw [he]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rfl

theorem dispatchCoarseExpectation_prepend (a : C) (out : CP × T)
    (ν : Measure R) [IsProbabilityMeasure ν] :
    dispatchCoarseExpectation schedule shift hx0 hx1
      (ν.map (dispatchPrependRecord schedule shift hx0 hx1 a out)) =
        1 + dispatchCoarseExpectation schedule shift hx0 hx1 ν := by
  have hm : Measurable (dispatchPrependRecord schedule shift hx0 hx1 a out) :=
    measurable_dispatchPrependRecord a measurable_const measurable_id
  rw [dispatchCoarseExpectation, lintegral_map (measurable_dispatchCoarseIntegrand schedule shift hx0 hx1) hm]
  have he (r : R) : (dispatchCoarseCount schedule shift hx0 hx1
      (dispatchPrependRecord schedule shift hx0 hx1 a out r).1.2 : ℝ≥0∞) =
      1 + (dispatchCoarseCount schedule shift hx0 hx1 r.1.2 : ℝ≥0∞) := by
    change (dispatchCoarseCount schedule shift hx0 hx1 (.coarse a out.1 :: r.1.2) : ℝ≥0∞) = _
    simp only [dispatchCoarseCount_cons, dispatchAttemptCoarse, Nat.cast_add, Nat.cast_one]
  simp_rw [he]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rfl

theorem dispatchFalseExpectation_ready (z : E) (a : C) (vs : List P) (d : M) (out : CP × T) :
    dispatchFalseExpectation schedule shift hx0 hx1 prior z
      (Measure.dirac (dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs d out)) =
        if dispatchAttemptFalse schedule shift hx0 hx1 prior z (.coarse a out.1) then 1 else 0 := by
  rw [dispatchFalseExpectation_dirac]
  change (dispatchFalseCount schedule shift hx0 hx1 prior z [.coarse a out.1] : ℝ≥0∞) = _
  rw [dispatchFalseCount_cons, dispatchFalseCount_nil]
  split_ifs <;> simp

theorem dispatchCoarseExpectation_ready (a : C) (vs : List P) (d : M) (out : CP × T) :
    dispatchCoarseExpectation schedule shift hx0 hx1
      (Measure.dirac (dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs d out)) = 1 := by
  rw [dispatchCoarseExpectation_dirac]
  change (dispatchCoarseCount schedule shift hx0 hx1 [.coarse a out.1] : ℝ≥0∞) = _
  simp only [dispatchCoarseCount_cons, dispatchAttemptCoarse, dispatchCoarseCount_nil, add_zero, Nat.cast_one]

end SqrtDiffusion.Algorithm
