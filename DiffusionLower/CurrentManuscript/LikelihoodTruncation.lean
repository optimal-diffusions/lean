import DiffusionLower.CurrentManuscript.TruncatedAverage

/-! Union bound and vector Chebyshev for the actual finite iid likelihood
truncation. The mean premise is the bias quantity controlled separately by
the posterior covariance theorem, rather than a probability certificate.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace DiffusionLower.CurrentManuscript
open SquareRoot.ImportanceCutoff

def truncatedWeightedVector {α : Type*} {m : ℕ}
    (W : α → ℝ) (f : α → EuclideanSpace ℝ (Fin m)) (A : ℝ) (y : α) :=
  if W y ≤ A then W y • f y else 0

theorem likelihood_average_probability_truncate {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m n : ℕ}
    (W : α → ℝ) (f : α → EuclideanSpace ℝ (Fin m))
    (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y) (hf : Measurable f)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ y, ‖f y‖ ≤ C)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r) (hn : 0 < n)
    (hmean : ‖∫ y, truncatedWeightedVector W f A y ∂μ‖ ≤ r / 2) :
    (iidLaw μ n).real {X | r < ‖weightedAverage W f n X‖} ≤
      (n : ℝ) * μ.real {y | A < W y} +
        4 * (∫ y, ‖truncatedWeightedVector W f A y‖ ^ 2 ∂μ) / ((n : ℝ) * r ^ 2) := by
  classical
  let low := truncatedWeightedVector W f A
  have hlow : Measurable low := Measurable.ite (measurableSet_le hW measurable_const)
    (hW.smul hf) measurable_const
  have hbound (y : α) : ‖low y‖ ≤ A * C := by
    dsimp only [low, truncatedWeightedVector]
    split_ifs with hy
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW0 y)]
      exact mul_le_mul hy (hC y) (norm_nonneg _) hA.le
    · simp only [norm_zero]
      positivity
  have hlowprob := iid_average_probability_le μ low hlow (A * C) hbound hn hr hmean
  have hhigh : (iidLaw μ n).real {X | ∃ i, A < W (X i)} ≤
      (n : ℝ) * μ.real {y | A < W y} := by
    calc
      _ = (iidLaw μ n).real (⋃ i : Fin n, {X | A < W (X i)}) := by
        congr 1
        ext X
        simp
      _ ≤ ∑ i : Fin n, (iidLaw μ n).real {X | A < W (X i)} :=
        measureReal_iUnion_fintype_le _
      _ = _ := by
        change (∑ i : Fin n, (iidLaw μ n).real {X | X i ∈ {y | A < W y}}) = _
        simp_rw [iidLaw_real_coordinate μ n _ (measurableSet_lt measurable_const hW)]
        simp
  have hsub : {X : Fin n → α | r < ‖weightedAverage W f n X‖} ⊆
      {X | ∃ i, A < W (X i)} ∪ {X | r < ‖(n : ℝ)⁻¹ • ∑ i, low (X i)‖} := by
    intro X hX
    by_cases hh : ∃ i, A < W (X i)
    · exact Or.inl hh
    · right
      have he : weightedAverage W f n X = (n : ℝ)⁻¹ • ∑ i, low (X i) := by
        unfold weightedAverage
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        have hi : W (X i) ≤ A := le_of_not_gt (fun h => hh ⟨i, h⟩)
        simp only [low, truncatedWeightedVector, ite_eq_left hi]
      change r < ‖(n : ℝ)⁻¹ • ∑ i, low (X i)‖
      rw [← he]
      exact hX
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hhigh hlowprob))

end DiffusionLower.CurrentManuscript
