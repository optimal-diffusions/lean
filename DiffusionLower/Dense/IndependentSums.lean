import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic

/-!
# Exact centered energies of independent finite vector sums

Supporting the fluctuation/bias split in `main_lower.tex`, `lem:dense-loss`.
All laws are the actual finite iid product. Boundedness supplies genuine L²;
no variance, covariance or independent-sum conclusion is assumed.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace DiffusionLower.Dense

variable {α I : Type*} [MeasurableSpace α] [Fintype I]
  {m : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]

/-- Pointwise bounded measurable vectors have genuine second moments. -/
theorem bounded_vector_memLp_two {f : α → EuclideanSpace ℝ (Fin m)}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (.of_forall hC)

private theorem centered_vector_energy_eq_sum_variance
    {f : α → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) =
      ∑ j : Fin m, variance (fun x => f x j) μ := by
  have hmean (j : Fin m) : (∫ y, f y ∂μ) j = ∫ y, f y j ∂μ :=
    eval_integral_piLp (hf.integrable (by norm_num)).eval_piLp j
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, hmean]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    exact (variance_eq_integral (hf.eval_piLp j).aemeasurable).symm
  · intro j _
    exact ((hf.eval_piLp j).sub (memLp_const _)).integrable_sq

private theorem vector_energy_eq_centered_add_mean
    {f : α → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) + ‖∫ y, f y ∂μ‖ ^ 2 := by
  rw [centered_vector_energy_eq_sum_variance μ hf]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum Finset.univ (fun j _ => (hf.eval_piLp j).integrable_sq), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_integral_piLp (hf.integrable (by norm_num)).eval_piLp,
    variance_eq_sub (hf.eval_piLp j)]
  simp only [Pi.pow_apply]
  ring

private theorem vector_centered_energy_le
    {f : α → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [vector_energy_eq_centered_add_mean μ hf]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem vector_sum_memLp_two
    {F : I → α → EuclideanSpace ℝ (Fin m)} (hF : ∀ i, MemLp (F i) 2 μ) :
    MemLp (fun v : I → α => ∑ i, F i (v i)) 2 (Measure.pi (fun _ : I => μ)) := by
  apply memLp_finsetSum
  intro i _
  exact (hF i).comp_measurePreserving (measurePreserving_eval (fun _ : I => μ) i)

private theorem integral_vector_sum_pi
    {F : I → α → EuclideanSpace ℝ (Fin m)} (hF : ∀ i, MemLp (F i) 2 μ) :
    (∫ v : I → α, ∑ i, F i (v i) ∂Measure.pi (fun _ : I => μ)) =
      ∑ i, ∫ x, F i x ∂μ := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_comp_eval (hF i).aestronglyMeasurable
  · intro i _
    exact ((hF i).comp_measurePreserving
      (measurePreserving_eval (fun _ : I => μ) i)).integrable (by norm_num)

/-- Exact Pythagorean identity for centered independent finite vector sums. -/
theorem independent_centered_sum_energy_eq
    {F : I → α → EuclideanSpace ℝ (Fin m)} (hF : ∀ i, Measurable (F i))
    (C : I → ℝ) (hC : ∀ i x, ‖F i x‖ ≤ C i) :
    (∫ v : I → α, ‖∑ i, (F i (v i) - ∫ x, F i x ∂μ)‖ ^ 2
      ∂Measure.pi (fun _ : I => μ)) =
      ∑ i, ∫ x, ‖F i x - ∫ y, F i y ∂μ‖ ^ 2 ∂μ := by
  have hL (i : I) := bounded_vector_memLp_two μ (hF i) (C i) (hC i)
  have hsum := vector_sum_memLp_two μ hL
  have hmean := integral_vector_sum_pi μ hL
  have hcenter : (fun v : I → α => ∑ i, (F i (v i) - ∫ x, F i x ∂μ)) =
      fun v => (∑ i, F i (v i)) - ∫ w : I → α, ∑ i, F i (w i)
        ∂Measure.pi (fun _ : I => μ) := by
    funext v
    rw [hmean, Finset.sum_sub_distrib]
  rw [show (fun v : I → α => ‖∑ i, (F i (v i) - ∫ x, F i x ∂μ)‖ ^ 2) =
      (fun v => ‖(∑ i, F i (v i)) - ∫ w : I → α, ∑ i, F i (w i)
        ∂Measure.pi (fun _ : I => μ)‖ ^ 2) from congrArg (fun g v => ‖g v‖ ^ 2) hcenter,
    centered_vector_energy_eq_sum_variance _ hsum]
  simp_rw [centered_vector_energy_eq_sum_variance μ (hL _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hv := variance_sum_pi (μ := fun _ : I => μ) (X := fun i x => F i x j)
    (fun i => (hL i).eval_piLp j)
  have he : (fun v : I → α => (∑ i, F i (v i)) j) = ∑ i, fun v : I → α => F i (v i) j := by
    funext v
    simp only [Finset.sum_apply]
    exact map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) j) _ _
  rw [he]
  exact hv

/-- Centering cannot increase the sum of independent second moments. -/
theorem independent_centered_sum_energy_le
    {F : I → α → EuclideanSpace ℝ (Fin m)} (hF : ∀ i, Measurable (F i))
    (C : I → ℝ) (hC : ∀ i x, ‖F i x‖ ≤ C i) :
    (∫ v : I → α, ‖∑ i, (F i (v i) - ∫ x, F i x ∂μ)‖ ^ 2
      ∂Measure.pi (fun _ : I => μ)) ≤
      ∑ i, ∫ x, ‖F i x‖ ^ 2 ∂μ := by
  rw [independent_centered_sum_energy_eq μ hF C hC]
  apply Finset.sum_le_sum
  intro i _
  exact vector_centered_energy_le μ (bounded_vector_memLp_two μ (hF i) (C i) (hC i))

/-- Exact fluctuation/bias splitting under the actual finite word law. -/
theorem independent_sum_energy_eq_centered_add_bias
    {F : I → α → EuclideanSpace ℝ (Fin m)} (hF : ∀ i, Measurable (F i))
    (C : I → ℝ) (hC : ∀ i x, ‖F i x‖ ≤ C i) :
    (∫ v : I → α, ‖∑ i, F i (v i)‖ ^ 2 ∂Measure.pi (fun _ : I => μ)) =
      (∫ v : I → α, ‖∑ i, (F i (v i) - ∫ x, F i x ∂μ)‖ ^ 2
        ∂Measure.pi (fun _ : I => μ)) + ‖∑ i, ∫ x, F i x ∂μ‖ ^ 2 := by
  have hL (i : I) := bounded_vector_memLp_two μ (hF i) (C i) (hC i)
  have h := vector_energy_eq_centered_add_mean _ (vector_sum_memLp_two μ hL)
  rw [integral_vector_sum_pi μ hL] at h
  simpa only [Finset.sum_sub_distrib] using h

end DiffusionLower.Dense
