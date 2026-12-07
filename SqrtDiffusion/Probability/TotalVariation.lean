import SqrtDiffusion.Probability.MeanHellinger

/-!
# Total variation of probability laws

The distance is the supremum of absolute differences on measurable events.
The pinned library has signed-measure total variation; this probability-law
interface keeps the conventional factor-one-half normalization explicit.
-/

open MeasureTheory

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total variation distance, normalized as the supremum over measurable events. -/
noncomputable def totalVariationDistance (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ℝ :=
  sSup {r : ℝ | ∃ s : Set Ω, MeasurableSet s ∧ r = |P.real s - Q.real s|}

private theorem eventDistances_nonempty (P Q : Measure Ω) :
    Set.Nonempty {r : ℝ | ∃ s : Set Ω, MeasurableSet s ∧ r = |P.real s - Q.real s|} := by
  exact ⟨0, ∅, MeasurableSet.empty, by simp⟩

private theorem abs_measureReal_sub_le_one (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (s : Set Ω) :
    |P.real s - Q.real s| ≤ 1 := by
  have hP0 : 0 ≤ P.real s := measureReal_nonneg
  have hQ0 : 0 ≤ Q.real s := measureReal_nonneg
  have hP1 : P.real s ≤ 1 := measureReal_le_one
  have hQ1 : Q.real s ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem eventDistances_bddAbove (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove {r : ℝ | ∃ s : Set Ω, MeasurableSet s ∧ r = |P.real s - Q.real s|} := by
  refine ⟨1, ?_⟩
  rintro r ⟨s, _hs, rfl⟩
  exact abs_measureReal_sub_le_one P Q s

theorem totalVariationDistance_le_of_forall (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (C : ℝ)
    (h : ∀ s : Set Ω, MeasurableSet s → |P.real s - Q.real s| ≤ C) :
    totalVariationDistance P Q ≤ C := by
  apply csSup_le (eventDistances_nonempty P Q)
  rintro r ⟨s, hs, rfl⟩
  exact h s hs

theorem abs_measureReal_sub_le_totalVariationDistance (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (s : Set Ω) (hs : MeasurableSet s) :
    |P.real s - Q.real s| ≤ totalVariationDistance P Q :=
  le_csSup (eventDistances_bddAbove P Q) ⟨s, hs, rfl⟩

theorem totalVariationDistance_nonneg (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ totalVariationDistance P Q := by
  simpa using abs_measureReal_sub_le_totalVariationDistance P Q ∅ MeasurableSet.empty

theorem totalVariationDistance_le_one (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    totalVariationDistance P Q ≤ 1 :=
  totalVariationDistance_le_of_forall P Q 1 (fun s _ ↦ abs_measureReal_sub_le_one P Q s)

@[simp]
theorem totalVariationDistance_self (P : Measure Ω) [IsProbabilityMeasure P] :
    totalVariationDistance P P = 0 := by
  apply le_antisymm _ (totalVariationDistance_nonneg P P)
  apply totalVariationDistance_le_of_forall
  intro s _
  simp

theorem totalVariationDistance_comm (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    totalVariationDistance P Q = totalVariationDistance Q P := by
  apply le_antisymm
  · apply totalVariationDistance_le_of_forall
    intro s hs
    rw [abs_sub_comm]
    exact abs_measureReal_sub_le_totalVariationDistance Q P s hs
  · apply totalVariationDistance_le_of_forall
    intro s hs
    rw [abs_sub_comm]
    exact abs_measureReal_sub_le_totalVariationDistance P Q s hs

theorem totalVariationDistance_triangle (P Q R : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    totalVariationDistance P R ≤ totalVariationDistance P Q + totalVariationDistance Q R := by
  apply totalVariationDistance_le_of_forall
  intro s hs
  exact (abs_sub_le (P.real s) (Q.real s) (R.real s)).trans
    (add_le_add (abs_measureReal_sub_le_totalVariationDistance P Q s hs)
      (abs_measureReal_sub_le_totalVariationDistance Q R s hs))

theorem totalVariationDistance_map_le {β : Type*} [MeasurableSpace β]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → β) (hf : Measurable f) :
    totalVariationDistance (P.map f) (Q.map f) ≤ totalVariationDistance P Q := by
  apply totalVariationDistance_le_of_forall
  intro s hs
  simpa only [measureReal_def, Measure.map_apply hf hs] using
    abs_measureReal_sub_le_totalVariationDistance P Q (f ⁻¹' s) (hf hs)

/-- The usual TV ≤ H comparison for the unhalved squared Hellinger convention. -/
theorem abs_measureReal_sub_le_sqrt_squaredHellinger (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (s : Set Ω) (hs : MeasurableSet s) :
    |P.real s - Q.real s| ≤ Real.sqrt (squaredHellinger P Q) := by
  classical
  let g : Ω → ℝ := fun x ↦ 2 * s.indicator (fun _ ↦ (1 : ℝ)) x - 1
  have hm : Measurable g := ((measurable_const.indicator hs).const_mul 2).sub measurable_const
  have hg (μ : Measure Ω) [IsProbabilityMeasure μ] : MemLp g 2 μ := by
    apply MemLp.of_bound hm.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ s <;> norm_num [g, hx]
  have hmean (μ : Measure Ω) [IsProbabilityMeasure μ] :
      (∫ x, g x ∂μ) = 2 * μ.real s - 1 := by
    have hi : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const 1).indicator hs
    change (∫ x, 2 * s.indicator (fun _ ↦ (1 : ℝ)) x - 1 ∂μ) = _
    rw [integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_indicator hs]
    simp
  have hsecond (μ : Measure Ω) [IsProbabilityMeasure μ] : (∫ x, g x ^ 2 ∂μ) = 1 := by
    calc
      _ = ∫ _x, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ s <;> norm_num [g, hx]
      _ = 1 := by simp
  have h := integral_sub_sq_le_two_hellinger_mul_integral_sq_add P Q g (hg P) (hg Q)
  rw [hmean P, hmean Q, hsecond P, hsecond Q] at h
  have hsq : (P.real s - Q.real s) ^ 2 ≤ squaredHellinger P Q := by nlinarith only [h]
  nlinarith [sq_abs (P.real s - Q.real s), Real.sq_sqrt (squaredHellinger_nonneg P Q),
    abs_nonneg (P.real s - Q.real s), Real.sqrt_nonneg (squaredHellinger P Q)]

theorem totalVariationDistance_le_sqrt_squaredHellinger (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    totalVariationDistance P Q ≤ Real.sqrt (squaredHellinger P Q) := by
  apply totalVariationDistance_le_of_forall
  exact abs_measureReal_sub_le_sqrt_squaredHellinger P Q

end SqrtDiffusion
