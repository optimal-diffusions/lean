import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.Positivity

/-!
# Unnormalized restricted query-law transfer

These are conditional reductions from an explicitly proved query domination.
They retain the original reached/history restriction and never normalize its
mass. The actual Gaussian-query domination and adaptive chronology must still
provide the premise before applying the source score-error assumption.
-/

open MeasureTheory
open scoped ENNReal

namespace SqrtDiffusion.Oracle

noncomputable section

variable {H E : Type*} [MeasurableSpace H] [MeasurableSpace E]

/-- The actual query law after retaining only the reached histories. -/
def restrictedQueryLaw (μ : Measure H) (retained : Set H) (query : H → E) : Measure E :=
  (μ.restrict retained).map query

theorem lintegral_restrictedQueryLaw (μ : Measure H) (retained : Set H)
    (query : H → E) (hq : Measurable query) (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂restrictedQueryLaw μ retained query) =
      ∫⁻ h in retained, f (query h) ∂μ :=
  lintegral_map hf hq

/-- Transfer every nonnegative test function before specializing to score error. -/
theorem restricted_query_integral_transfer (μ : Measure H) (retained : Set H)
    (query : H → E) (hq : Measurable query) (ν : Measure E) (C : ℝ≥0∞)
    (hdom : restrictedQueryLaw μ retained query ≤ C • ν)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ h in retained, f (query h) ∂μ) ≤ C * ∫⁻ x, f x ∂ν := by
  rw [← lintegral_restrictedQueryLaw μ retained query hq f hf,
    ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' hdom le_rfl

section Norm

variable [NormedAddCommGroup E] [BorelSpace E]

/-- Retained Markov bound with the original unnormalized history measure. -/
theorem restricted_query_error_probability (μ : Measure H) (retained : Set H)
    (query : H → E) (hq : Measurable query) (ν : Measure E) (C errorBudget : ℝ≥0∞)
    (hdom : restrictedQueryLaw μ retained query ≤ C • ν)
    (error : E → E) (he : Measurable error) (threshold : ℝ) (ht : 0 < threshold)
    (herror : (∫⁻ x, ENNReal.ofReal (‖error x‖ ^ 2) ∂ν) ≤ errorBudget) :
    (μ.restrict retained) {h | threshold < ‖error (query h)‖} ≤
      (C * errorBudget) / ENNReal.ofReal (threshold ^ 2) := by
  have hf : Measurable (fun x => ENNReal.ofReal (‖error x‖ ^ 2)) :=
    (he.norm.pow_const 2).ennreal_ofReal
  have htransfer := restricted_query_integral_transfer μ retained query hq ν C hdom
    (fun x => ENNReal.ofReal (‖error x‖ ^ 2)) hf
  have hmarkov := meas_ge_le_lintegral_div (μ := μ.restrict retained)
    (hf.comp hq).aemeasurable
    (show ENNReal.ofReal (threshold ^ 2) ≠ 0 from
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht)).ne') ENNReal.ofReal_ne_top
  apply le_trans (measure_mono (show {h | threshold < ‖error (query h)‖} ⊆
    {h | ENNReal.ofReal (threshold ^ 2) ≤ ENNReal.ofReal (‖error (query h)‖ ^ 2)} from ?_))
    (hmarkov.trans ?_)
  · intro h hh
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hh.le 2)
  · exact mul_le_mul' (htransfer.trans (mul_le_mul' le_rfl herror)) le_rfl

end Norm
end
end SqrtDiffusion.Oracle
