import SqrtDiffusion.Algorithm.UniformDyadicSelector

/-! A single successful probe bank at the maximum admissible interval
certifies every potential rejected interval on the same visit. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.UniformDyadicSelector

theorem all_rejected_estimates_of_capacity_pass {N J i : ℕ} (hi : i < N)
    {hf σ est F : ℝ} (hhf : 0 < hf) (hσ : 0 ≤ σ)
    (hPass : capacity J i hi ≠ 0 →
      est ≤ (5/4:ℝ)*F+σ/(8*step hf (capacity J i hi))) :
    ∀ j, Allowed N J i j → chooseLevel J i hi hf σ est < j →
      est ≤ (5/4:ℝ)*F+3*σ/(16*step hf j) := by
  intro j hj hjrej
  have hjp : 0 < j := Nat.zero_lt_of_lt hjrej
  have hCap : capacity J i hi ≠ 0 := (hjp.trans_le (le_capacity hi hj)).ne'
  let H := step hf (capacity J i hi)
  let h := step hf j
  have hH : 0 < H := step_pos hhf _
  have hh : 0 < h := step_pos hhf _
  have hle : h ≤ H := step_le_of_le hhf.le (le_capacity hi hj)
  have hInv : σ/(8*H) ≤ σ/(8*h) :=
    div_le_div_of_nonneg_left hσ (by positivity) (by linarith only [hle])
  have hTres : σ/(8*h) ≤ 3*σ/(16*h) := by
    have he : σ/(8*h) = (2*σ)/(16*h) := by field_simp; ring
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [hσ]) (by positivity)
  exact (hPass hCap).trans (add_le_add le_rfl (hInv.trans hTres))

end SqrtDiffusion.Algorithm.UniformDyadicSelector
