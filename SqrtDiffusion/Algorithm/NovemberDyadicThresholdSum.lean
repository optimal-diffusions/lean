import SqrtDiffusion.Algorithm.UniformDyadicSelector

/-! Geometric cost of thresholding aligned dyadic lengths. No process,
probability law, or covariance input is needed for this pointwise bound. -/
noncomputable section
open Finset
namespace SqrtDiffusion.Algorithm.UniformDyadicSelector

/-- Exactly the finite series of reciprocal lengths, including its last remainder. -/
theorem sum_inv_step_add_remainder {hf : ℝ} (hhf : 0 < hf) (n : ℕ) :
    (∑ j ∈ range n, (step hf j)⁻¹)+2*(step hf n)⁻¹ = 2*hf⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,step_succ]
    have hcancel : 2*(2*step hf n)⁻¹ = (step hf n)⁻¹ := by
      field_simp [(step_pos hhf n).ne']
    rw [hcancel]
    linarith only [ih]

/-- If we discard every reciprocal below whose length the test fails, the
remaining geometric tail costs at most twice the cutoff, including equality
at a discarded threshold. -/
theorem sum_inv_step_below_cutoff (n : ℕ) {hf cutoff : ℝ} (hhf : 0 < hf)
    (hc : 0 ≤ cutoff) :
    (∑ j ∈ range n, if (step hf j)⁻¹ < cutoff then (step hf j)⁻¹ else 0) ≤ 2*cutoff := by
  classical
  induction n generalizing hf with
  | zero => simp [hc]
  | succ n ih =>
    by_cases hfirst : hf⁻¹ < cutoff
    · calc
        _ ≤ ∑ j ∈ range (n+1), (step hf j)⁻¹ := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs
          · exact le_rfl
          · exact inv_nonneg.mpr (step_pos hhf j).le
        _ ≤ 2*hf⁻¹ := by
          linarith only [sum_inv_step_add_remainder hhf (n+1),inv_nonneg.mpr (step_pos hhf (n+1)).le]
        _ ≤ 2*cutoff := by linarith only [hfirst]
    · rw [Finset.sum_range_succ', step_zero, ite_eq_right hfirst,add_zero]
      have he (j : ℕ) : step hf (j+1) = step (2*hf) j := by
        rw [step_succ,step,step]
        ring
      simp_rw [he]
      exact ih (by positivity)

/-- The manuscript's exact threshold is a strict reciprocal cutoff. -/
theorem paper_threshold_iff_inv_step {hf σ A₀ y : ℝ} (hhf : 0 < hf) (hσ : 0 < σ)
    (hA₀ : 0 < A₀) (j : ℕ) :
    4*σ/(A₀*step hf j) < y ↔ (step hf j)⁻¹ < A₀*y/(4*σ) := by
  rw [div_lt_iff₀ (mul_pos hA₀ (step_pos hhf j)),inv_eq_one_div,
    div_lt_div_iff₀ (step_pos hhf j) (show 0 < 4*σ by positivity)]
  ring_nf

/-- The pointwise counting inequality, with explicit constant 1/2.
It applies to the full scale sum, so removing the coarse or edge scales
only decreases the left side. -/
theorem sum_inv_step_above_paper_threshold {hf σ A₀ y : ℝ} (hhf : 0 < hf)
    (hσ : 0 < σ) (hA₀ : 0 < A₀) (hy : 0 ≤ y) (J : ℕ) :
    (∑ j ∈ range (J+1), if 4*σ/(A₀*step hf j) < y then (step hf j)⁻¹ else 0) ≤
      A₀*y/(2*σ) := by
  classical
  simp_rw [paper_threshold_iff_inv_step hhf hσ hA₀]
  calc
    _ ≤ 2*(A₀*y/(4*σ)) := sum_inv_step_below_cutoff (J+1) hhf (by positivity)
    _ = _ := by ring

end SqrtDiffusion.Algorithm.UniformDyadicSelector
