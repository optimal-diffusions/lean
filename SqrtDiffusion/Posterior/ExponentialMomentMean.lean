import SqrtDiffusion.Posterior.RealTiltRawPartition

/-! # A genuine exponential moment gives integrability and a linear mean bound

Integrability of the statistic is derived before Jensen's inequality is used;
no conclusion relies on a totalized integral of a nonintegrable function.
-/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The logarithm, rather than the exponential budget itself, controls the mean. -/
theorem integrable_and_integral_le_of_exp_bound {Θ : Ω → ℝ}
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0≤Θ x) {θ D : ℝ} (hθ : 0<θ)
    (he : Integrable (fun x => Real.exp (θ*Θ x)) μ)
    (hb : (∫ x, Real.exp (θ*Θ x) ∂μ)≤Real.exp D) :
    Integrable Θ μ ∧ (∫ x, Θ x ∂μ)≤D/θ := by
  have hi : Integrable (fun x => θ*Θ x) μ :=
    he.mono' (hΘm.const_mul θ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hθ.le (hΘ x))]
      linarith [Real.add_one_le_exp (θ*Θ x)])
  have hI : Integrable Θ μ := by
    convert hi.const_mul (1/θ) using 1
    funext x
    field_simp
  refine ⟨hI,?_⟩
  have hj := integral_le_log_exp_integral hi he
  have hlog := Real.log_le_log (integral_exp_pos he) hb
  rw [Real.log_exp] at hlog
  rw [integral_const_mul] at hj
  apply (le_div_iff₀ hθ).2
  nlinarith

end SqrtDiffusion.Posterior
