import SqrtDiffusion.Predictor.NovemberPaperGridScalars
import SqrtDiffusion.Algorithm.UniformDyadicSelector

/-! The selector's actual probe duration lies within the rounded paper
bounds, including at an arbitrary admissible capacity. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.Algorithm.UniformDyadicSelector

theorem paper_dyadic_step_supplies_probe_geometry
    {U D η ch k : ℝ} (hU : 0 < U) (hD : 1 ≤ D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hch : 0 < ch) (hk : 0 < k) :
    let σ := ch/(4*k)
    let J := paperGridDepth U D σ η
    let hf := paperFineStep U D σ
    1 ≤ U*D/(4*σ) → ∀ j ≤ J,
      let H := step hf j
      0 < H ∧ ch/(2*k*D) ≤ H ∧ H ≤ ch/k ∧ k*η*H*D ≤ ch := by
  intro σ J hf hcount j hj H
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨hhf,hlo,_,_⟩ := fine_step_rounding hU hD0 hσ hcount
  have hlow : hf ≤ H := by
    rw [← step_zero hf]
    exact step_le_of_le hhf.le (Nat.zero_le j)
  have hupp : H ≤ paperCoarseStep U D σ η := by
    have h := step_le_of_le hhf.le hj
    change step hf j ≤ step hf J at h
    simpa only [H,step,cells,Nat.cast_pow,Nat.cast_ofNat,paperCoarseStep,J,hf] using h
  obtain ⟨hH,⟨hLev,_⟩,hStep,_,hDim⟩ :=
    optimized_parameter_check hU hD hch hk hη hη1 hcount hlow hupp
  have hn : ch/(2*k*D) = 2*σ/D := by dsimp only [σ]; field_simp; ring
  have hHi : H ≤ ch/k := by
    have hx := mul_le_mul_of_nonneg_left hLev (mul_nonneg hk.le hH.le)
    apply (le_div_iff₀ hk).mpr
    nlinarith only [hx,hStep]
  exact ⟨hH,by rw [hn]; exact hlo.trans hlow,hHi,hDim⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath
