import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# The scalar dense loss gate

This is the generic Chebyshev consumer used after the actual mean and variance
loss bounds have been proved. Boundedness establishes genuine second moments;
the event probability remains extended valued throughout.
-/

namespace DiffusionLower.Dense

open MeasureTheory ProbabilityTheory

/-- If the actual mean is at most one-quarter of the budget, exceeding half
that budget has probability at most sixteen times variance over budget squared. -/
theorem measure_loss_gate_le_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (_hC0 : 0 ≤ C) (hC : ∀ x, |f x| ≤ C)
    {E : ℝ} (hE : 0 < E) (hmean : (∫ x, f x ∂μ) ≤ E/4) :
    μ {x | E/2 < f x} ≤ ENNReal.ofReal (16 * variance f μ / E^2) := by
  have hLp : MemLp f 2 μ :=
    MemLp.of_bound hf.aestronglyMeasurable C
      (.of_forall (by simpa only [Real.norm_eq_abs] using hC))
  calc
    _ ≤ μ {x | E/4 ≤ |f x - ∫ y, f y ∂μ|} := by
      apply measure_mono
      intro x hx
      change E/4 ≤ |f x - ∫ y, f y ∂μ|
      have hx' : E/2 < f x := hx
      have hdev : E/4 ≤ f x - ∫ y, f y ∂μ := by linarith
      exact hdev.trans (le_abs_self _)
    _ ≤ ENNReal.ofReal (variance f μ / (E/4)^2) :=
      meas_ge_le_variance_div_sq hLp (by positivity)
    _ = _ := by
      congr 1
      field_simp
      ring

end DiffusionLower.Dense
