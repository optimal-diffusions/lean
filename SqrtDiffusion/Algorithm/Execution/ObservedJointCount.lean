import SqrtDiffusion.Algorithm.Execution.MomentJointObservation
import SqrtDiffusion.Algorithm.Execution.FiniteListObservations

/-! # Counts and the first joint-statistical failure in an ordered observed list -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
variable {ι : Type*} [Fintype ι] {J : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "O" => MomentObservation J ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def observedJointCount (z : E) (os : List O) : ℕ :=
  (os.map fun o => if ObservedMomentJointBad prior z o then 1 else 0).sum

def firstJointFailure (z : E) (os : List O) : Option ℕ :=
  os.findIdx? (fun o => decide (ObservedMomentJointBad prior z o))

@[simp] theorem observedJointCount_nil (z : E) : observedJointCount prior z ([] : List O) = 0 := rfl

@[simp] theorem observedJointCount_cons (z : E) (o : O) (os : List O) :
    observedJointCount prior z (o :: os) =
      (if ObservedMomentJointBad prior z o then 1 else 0) + observedJointCount prior z os := rfl

theorem observedJointCount_append (z : E) (xs ys : List O) :
    observedJointCount prior z (xs ++ ys) = observedJointCount prior z xs + observedJointCount prior z ys := by
  simp only [observedJointCount, List.map_append, List.sum_append]

theorem observedJointCount_le_length (z : E) (os : List O) : observedJointCount prior z os ≤ os.length := by
  induction os with
  | nil => rfl
  | cons o os ih => rw [observedJointCount_cons]; split_ifs <;> simp only [List.length_cons] <;> omega

theorem observedJointCount_pos_iff (z : E) (os : List O) :
    0 < observedJointCount prior z os ↔ ∃ o ∈ os, ObservedMomentJointBad prior z o := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [observedJointCount_cons, Nat.add_pos_iff_pos_or_pos, ih]
    by_cases ho : ObservedMomentJointBad prior z o <;> simp [ho]

theorem observedJointCount_eq_zero_iff (z : E) (os : List O) :
    observedJointCount prior z os = 0 ↔ ∀ o ∈ os, ¬ ObservedMomentJointBad prior z o := by
  constructor
  · intro hz o ho hbad
    have hp := (observedJointCount_pos_iff prior z os).mpr ⟨o, ho, hbad⟩
    omega
  · intro h
    by_contra hn
    have hp : 0 < observedJointCount prior z os := by omega
    obtain ⟨o, ho, hbad⟩ := (observedJointCount_pos_iff prior z os).mp hp
    exact h o ho hbad

theorem firstJointFailure_none_iff (z : E) (os : List O) :
    firstJointFailure prior z os = none ↔ observedJointCount prior z os = 0 := by
  rw [observedJointCount_eq_zero_iff]
  simp only [firstJointFailure, List.findIdx?_eq_none_iff, decide_eq_false_iff_not]

/-- Its named position is bad and every earlier completed array is jointly accurate. -/
theorem firstJointFailure_some_iff (z : E) (os : List O) (i : ℕ) :
    firstJointFailure prior z os = some i ↔ ∃ hi : i < os.length,
      ObservedMomentJointBad prior z os[i] ∧
        ∀ j (hj : j < i), ¬ ObservedMomentJointBad prior z (os[j]'(Nat.lt_trans hj hi)) := by
  simp only [firstJointFailure, List.findIdx?_eq_some_iff_getElem, decide_eq_true_eq]

theorem measurable_observedJointCount :
    Measurable (fun q : E × List O => observedJointCount prior q.1 q.2) := by
  unfold observedJointCount
  exact measurable_finiteList_param_sum _
    (measurable_const.ite (measurable_observedMomentJointBad prior).setOf measurable_const)

theorem measurable_firstJointFailure :
    Measurable (fun q : E × List O => firstJointFailure prior q.1 q.2) := by
  unfold firstJointFailure
  have hb : Measurable (fun q : E × O => if ObservedMomentJointBad prior q.1 q.2 then true else false) :=
    measurable_const.ite (measurable_observedMomentJointBad prior).setOf measurable_const
  have hd : Measurable (fun q : E × O => decide (ObservedMomentJointBad prior q.1 q.2)) := by
    convert hb using 1
    funext q
    by_cases h : ObservedMomentJointBad prior q.1 q.2 <;> simp [h]
  exact measurable_finiteList_param_findIdx (fun q : E × O => decide (ObservedMomentJointBad prior q.1 q.2)) hd

/-- Positional containment preserves repeated bad observations. -/
theorem observedJointCount_sublist (z : E) {xs ys : List O} (h : List.Sublist xs ys) :
    observedJointCount prior z xs ≤ observedJointCount prior z ys := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons o h ih => rw [observedJointCount_cons]; omega
  | cons_cons o h ih => rw [observedJointCount_cons, observedJointCount_cons]; omega

theorem observedJointCount_flatten (z : E) (oss : List (List O)) :
    observedJointCount prior z oss.flatten = (oss.map (observedJointCount prior z)).sum := by
  induction oss with
  | nil => rfl
  | cons os oss ih => simp only [List.flatten_cons, observedJointCount_append, List.map_cons, List.sum_cons, ih]

theorem observedJointCount_ofFn (z : E) {n : ℕ} (os : Fin n → O) :
    observedJointCount prior z (List.ofFn os) =
      ∑ i : Fin n, if ObservedMomentJointBad prior z (os i) then 1 else 0 := by
  simp [observedJointCount, List.map_ofFn, List.sum_ofFn]

end SqrtDiffusion.Algorithm.Execution
