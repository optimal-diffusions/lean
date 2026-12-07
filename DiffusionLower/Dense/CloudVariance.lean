import DiffusionLower.Dense.Variance
import DiffusionLower.Dense.Grid

/-!
# Grouped replacement variance for dense clouds

The coordinate set is the actual finite dependent sum of all cloud words.
Global boundedness and replacement hypotheses are structural properties of
its integrand; the variance is taken under the literal independent word law.
-/

namespace DiffusionLower.Dense

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Group the actual one-word square sensitivities by cloud. -/
theorem sum_sigma_sq_div_size {η : Type*} [Fintype η]
    (n : η → ℕ) (hn : ∀ i, 0 < n i) (A : ℝ) :
    (∑ ij : Σ i, Fin (n i), (A/(n ij.1 : ℝ))^2) =
      A^2 * ∑ i : η, (n i : ℝ)⁻¹ := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hn i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Bounded replacement of one word in cloud `i` gives inverse-size variance,
with square integrability proved by the earlier bounded product theorem. -/
theorem variance_le_sum_inv_cloud_sizes {η α : Type*} [Fintype η] [DecidableEq η]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : η → ℕ) (hn : ∀ i, 0 < n i)
    {f : ((Σ i, Fin (n i)) → α) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v, |f v| ≤ C)
    (A : ℝ) (_hA : 0 ≤ A)
    (hreplace : ∀ (v : (Σ i, Fin (n i)) → α) (ij : Σ i, Fin (n i)) (y : α),
      |f (Function.update v ij y)-f v| ≤ A/(n ij.1 : ℝ)) :
    variance f (Measure.pi (fun _ : Σ i, Fin (n i) => μ)) ≤
      A^2 * ∑ i : η, (n i : ℝ)⁻¹ := by
  apply (variance_le_sum_sq_replacement μ hf hC0 hC
    (fun ij : Σ i, Fin (n i) => A/(n ij.1 : ℝ)) hreplace).trans_eq
  exact sum_sigma_sq_div_size n hn A

/-- On the source's actual doubling grid, the grouped variance is at most
`A² 2⁻ᵐ`, before substituting the physical loss's proved replacement constant. -/
theorem variance_le_dense_cloud_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (m : ℕ)
    {f : ((Σ i : Fin m, Fin (cloudSize m i.val)) → α) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v, |f v| ≤ C)
    (A : ℝ) (hA : 0 ≤ A)
    (hreplace : ∀ (v : (Σ i : Fin m, Fin (cloudSize m i.val)) → α)
      (ij : Σ i : Fin m, Fin (cloudSize m i.val)) (y : α),
      |f (Function.update v ij y)-f v| ≤ A/(cloudSize m ij.1.val : ℝ)) :
    variance f (Measure.pi (fun _ : Σ i : Fin m, Fin (cloudSize m i.val) => μ)) ≤
      A^2/(2 : ℝ)^m := by
  apply (variance_le_sum_inv_cloud_sizes μ (fun i : Fin m => cloudSize m i.val)
    (fun i => cloudSize_pos m i.val) hf hC0 hC A hA hreplace).trans
  have hgrid : (∑ i : Fin m, (cloudSize m i.val : ℝ)⁻¹) ≤ 1/(2 : ℝ)^m := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (cloudSize m i : ℝ)⁻¹)]
    exact sum_inv_cloudSize_le m
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hgrid (sq_nonneg A)

end DiffusionLower.Dense
