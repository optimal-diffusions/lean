import SqrtDiffusion.Probability.RecordedStopping
import SqrtDiffusion.Probability.FiniteHistory

/-!
# First-stop truncation of finite recorded histories

Each decision sees only its current prefix. The first triggered decision is
selected, coordinates after that time are replaced by designated absorbing
values, and a stop flag is recorded. If no decision triggers, the sentinel
n+1 is used and the full history is retained.
-/

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {n : ℕ}

def firstStopPredicate
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) (k : ℕ) : Prop :=
  if h : k ≤ n then σ ⟨k, Nat.lt_succ_of_le h⟩ (frestrictLe₂ h x) = true else k = n + 1

omit [∀ i, MeasurableSpace (X i)] in
private theorem firstStop_exists
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) : ∃ k, firstStopPredicate σ x k := by
  exact ⟨n + 1, by simp [firstStopPredicate]⟩

noncomputable def firstStop
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) : ℕ := by
  classical
  exact Nat.find (firstStop_exists σ x)

omit [∀ i, MeasurableSpace (X i)] in
theorem firstStop_le_succ
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) : firstStop σ x ≤ n + 1 := by
  classical
  exact Nat.find_min' (firstStop_exists σ x) (by simp [firstStopPredicate])

omit [∀ i, MeasurableSpace (X i)] in
theorem firstStop_is_stop
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) (h : firstStop σ x ≤ n) :
    σ ⟨firstStop σ x, Nat.lt_succ_of_le h⟩ (frestrictLe₂ h x) = true := by
  classical
  have hs : firstStopPredicate σ x (firstStop σ x) := Nat.find_spec (firstStop_exists σ x)
  simpa only [firstStopPredicate, dite_eq_left h] using hs

omit [∀ i, MeasurableSpace (X i)] in
theorem firstStop_no_earlier
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) (i : Fin (n + 1)) (hi : (i : ℕ) < firstStop σ x) :
    σ i (frestrictLe₂ (Nat.le_of_lt_succ i.isLt) x) ≠ true := by
  classical
  have hs := Nat.find_min (firstStop_exists σ x) hi
  simpa only [firstStopPredicate, dite_eq_left (Nat.le_of_lt_succ i.isLt)] using hs

theorem measurable_firstStop
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (hσ : ∀ i, Measurable (σ i)) : Measurable (firstStop σ) := by
  classical
  apply measurable_find (firstStop_exists σ)
  intro k
  by_cases h : k ≤ n
  · simp only [firstStopPredicate, dite_eq_left h]
    exact ((hσ ⟨k, Nat.lt_succ_of_le h⟩).comp (measurable_frestrictLe₂ h))
      (measurableSet_singleton true)
  · simp only [firstStopPredicate, dite_eq_right h]
    by_cases hk : k = n + 1 <;> simp [hk]

noncomputable def firstStopFlag
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) : Bool :=
  if firstStop σ x ≤ n then true else false

omit [∀ i, MeasurableSpace (X i)] in
@[simp]
theorem firstStopFlag_eq_true
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) : firstStopFlag σ x = true ↔ firstStop σ x ≤ n := by
  by_cases h : firstStop σ x ≤ n <;> simp [firstStopFlag, h]

theorem measurable_firstStopFlag
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (hσ : ∀ i, Measurable (σ i)) : Measurable (firstStopFlag σ) := by
  exact Measurable.ite ((measurable_firstStop σ hσ) measurableSet_Iic) measurable_const measurable_const

noncomputable def truncateAtFirstStop (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) : Π j : Iic n, X j :=
  fun j ↦ if (j : ℕ) ≤ firstStop σ x then x j else a j

theorem measurable_truncateAtFirstStop (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (hσ : ∀ i, Measurable (σ i)) : Measurable (truncateAtFirstStop a σ) := by
  apply Measurable.of_eval
  intro j
  exact Measurable.ite ((measurable_firstStop σ hσ) measurableSet_Ici)
    (measurable_pi_apply j) measurable_const

omit [∀ i, MeasurableSpace (X i)] in
theorem truncateAtFirstStop_prefix (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) (j : Iic n) (hj : (j : ℕ) ≤ firstStop σ x) :
    truncateAtFirstStop a σ x j = x j := by
  simp only [truncateAtFirstStop, ite_eq_left hj]

omit [∀ i, MeasurableSpace (X i)] in
theorem truncateAtFirstStop_after (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (x : Π j : Iic n, X j) (j : Iic n) (hj : firstStop σ x < j) :
    truncateAtFirstStop a σ x j = a j := by
  simp only [truncateAtFirstStop, ite_eq_right (not_le.mpr hj)]

/-- The constant-three original-history bound for the constructed first-stop records. -/
theorem squaredHellinger_le_three_firstStop
    (P Q : Measure (Π j : Iic n, X j)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (hσ : ∀ i, Measurable (σ i)) :
    squaredHellinger P Q ≤ 3 * P.real {x | firstStopFlag σ x = true} +
      3 * squaredHellinger
        (P.map (stoppedRecord (truncateAtFirstStop a σ) (firstStopFlag σ)))
        (Q.map (stoppedRecord (truncateAtFirstStop a σ) (firstStopFlag σ))) :=
  squaredHellinger_le_three_stoppedRecord P Q _ (measurable_truncateAtFirstStop a σ hσ)
    _ (measurable_firstStopFlag σ hσ)

/-- Terminal total variation for the same first-stop construction. -/
theorem totalVariationDistance_map_le_firstStop {β : Type*} [MeasurableSpace β]
    (P Q : Measure (Π j : Iic n, X j)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a : ∀ i, X i)
    (σ : (i : Fin (n + 1)) → (Π j : Iic (i : ℕ), X j) → Bool)
    (hσ : ∀ i, Measurable (σ i))
    (f : (Π j : Iic n, X j) → β) (hf : Measurable f) (ε₁ ε₂ : ℝ)
    (hstop : P.real {x | firstStopFlag σ x = true} ≤ ε₁)
    (hH : squaredHellinger
      (P.map (stoppedRecord (truncateAtFirstStop a σ) (firstStopFlag σ)))
      (Q.map (stoppedRecord (truncateAtFirstStop a σ) (firstStopFlag σ))) ≤ ε₂) :
    totalVariationDistance (P.map f) (Q.map f) ≤ 3 * ε₁ + Real.sqrt ε₂ + 2 * ε₂ :=
  totalVariationDistance_map_le_stoppedRecord P Q _ (measurable_truncateAtFirstStop a σ hσ)
    _ (measurable_firstStopFlag σ hσ) f hf ε₁ ε₂ hstop hH

end SqrtDiffusion
