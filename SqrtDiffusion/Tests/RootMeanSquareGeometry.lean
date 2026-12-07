import SqrtDiffusion.Tests.RootMeanSquare
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Deterministic RMS triangle and bounded perturbations -/

noncomputable section
open MeasureTheory

namespace SqrtDiffusion.Tests

variable {Ω F : Type*} [NormedAddCommGroup F]

/-- Finite RMS is a fixed nonnegative multiple of the actual finite-product L² norm. -/
theorem rootMeanSquare_eq_scaled_norm (J : ℕ) (f : Fin J → Ω → F) (ω : Ω) :
    rootMeanSquare J f ω = Real.sqrt ((J : ℝ)⁻¹) *
      ‖WithLp.toLp 2 (fun i : Fin J => f i ω)‖ := by
  rw [rootMeanSquare, Real.sqrt_mul (by positivity : 0 ≤ (J : ℝ)⁻¹), PiLp.norm_eq_of_L2]

/-- RMS triangle for arbitrary dependent error arrays. -/
theorem rootMeanSquare_le_add_difference (J : ℕ) (f g : Fin J → Ω → F) (ω : Ω) :
    rootMeanSquare J f ω ≤ rootMeanSquare J g ω + rootMeanSquare J (fun i ω => f i ω - g i ω) ω := by
  rw [rootMeanSquare_eq_scaled_norm, rootMeanSquare_eq_scaled_norm, rootMeanSquare_eq_scaled_norm]
  have hn : ‖WithLp.toLp 2 (fun i : Fin J => f i ω)‖ ≤
      ‖WithLp.toLp 2 (fun i : Fin J => g i ω)‖ +
      ‖WithLp.toLp 2 (fun i : Fin J => f i ω - g i ω)‖ := by
    have heq : WithLp.toLp 2 (fun i : Fin J => f i ω - g i ω) =
        WithLp.toLp 2 (fun i : Fin J => f i ω) - WithLp.toLp 2 (fun i : Fin J => g i ω) := rfl
    rw [heq]
    have htri := norm_add_le (WithLp.toLp 2 (fun i : Fin J => g i ω))
      (WithLp.toLp 2 (fun i : Fin J => f i ω) - WithLp.toLp 2 (fun i : Fin J => g i ω))
    rw [add_sub_cancel] at htri
    exact htri
  simpa only [mul_add] using mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)

/-- A uniform deterministic node bound gives its exact RMS bound. -/
theorem rootMeanSquare_le_of_node_bounds (J : ℕ) (hJ : 0 < J) (f : Fin J → Ω → F)
    (ω : Ω) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i, ‖f i ω‖ ≤ B) : rootMeanSquare J f ω ≤ B := by
  apply (Real.sqrt_le_left hB).mpr
  have hsum : (∑ i, ‖f i ω‖ ^ 2) ≤ ∑ _ : Fin J, B ^ 2 :=
    Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hf i) 2)
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (J : ℝ)⁻¹)).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hJ.ne'), one_mul]

end SqrtDiffusion.Tests
