import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Current manuscript Appendix K, equation `eq:params`.
These are direct consequences of the displayed admissibility inequalities;
no algorithmic or probabilistic supplier is taken as a hypothesis. -/

namespace SqrtDiffusion.CurrentUpper

/-- All four relations in `eq:params`, with `L_h` expanded. -/
theorem admissible_parameter_margins {σ D η ell h : ℝ}
    (hσ : 0 < σ) (hD : 0 < D) (hell : 0 ≤ ell)
    (hlo : σ / (2 * D) ≤ h)
    (hhi : h ≤ σ / max (Real.sqrt D) (η * D)) :
    ell * h * (4 * σ / h) = 4 * σ * ell ∧
      ell * h * Real.sqrt D ≤ σ * ell ∧
      ell * η * h * D ≤ σ * ell ∧
      4 * Real.sqrt D ≤ 4 * σ / h ∧ 4 * σ / h ≤ 8 * D := by
  have hh : 0 < h := lt_of_lt_of_le (div_pos hσ (by positivity)) hlo
  have hN : 0 < max (Real.sqrt D) (η * D) :=
    lt_of_lt_of_le (Real.sqrt_pos.2 hD) (le_max_left _ _)
  have hprod := (le_div_iff₀ hN).1 hhi
  have hsqrt : h * Real.sqrt D ≤ σ :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.le).trans hprod
  have heta : h * (η * D) ≤ σ :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le).trans hprod
  have hupper := (div_le_iff₀ (show 0 < 2 * D by positivity)).1 hlo
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · nlinarith [mul_le_mul_of_nonneg_left hsqrt hell]
  · nlinarith [mul_le_mul_of_nonneg_left heta hell]
  · apply (le_div_iff₀ hh).2
    nlinarith
  · apply (div_le_iff₀ hh).2
    nlinarith

/-- The extra fine-step bound following `eq:params`. -/
theorem fine_step_level {σ D h : ℝ} (_hσ : 0 < σ) (hD : 0 < D)
    (hh : 0 < h) (hf : h ≤ σ / D) : 4 * D ≤ 4 * σ / h := by
  have hp := (le_div_iff₀ hD).1 hf
  apply (le_div_iff₀ hh).2
  nlinarith

end SqrtDiffusion.CurrentUpper
