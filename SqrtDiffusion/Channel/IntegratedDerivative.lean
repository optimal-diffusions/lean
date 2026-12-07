import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set

namespace T2IntegratedDerivative

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f fprime : ℝ → X → ℝ} {a b B : ℝ}

/-- Joint measurability, integrability of each space section, and a common L¹ bound
on the compact time interval imply space-time integrability. No pointwise
space envelope is required. -/
theorem integrable_prod_restrict_uIoc_of_uniform_integral_norm_le
    (hm : Measurable (Function.uncurry fprime))
    (hi : ∀ t ∈ uIcc a b, Integrable (fprime t) μ)
    (hb : ∀ t ∈ uIcc a b, (∫ x, ‖fprime t x‖ ∂μ) ≤ B) :
    Integrable (Function.uncurry fprime) ((volume.restrict (uIoc a b)).prod μ) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact hi t (uIoc_subset_uIcc ht)
  · apply (intervalIntegrable_const (c := B) (a := a) (b := b) (μ := volume)).def'.mono'
      hm.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    exact hb t (uIoc_subset_uIcc ht)

/-- Space-time integrability guarantees that the averaged derivative is
interval-integrable; the iterated integral is not using a nonintegrability
convention. -/
theorem intervalIntegrable_integral_of_integrable_prod
    (hi : Integrable (Function.uncurry fprime)
      ((volume.restrict (uIoc a b)).prod μ)) :
    IntervalIntegrable (fun t => ∫ x, fprime t x ∂μ) volume a b :=
  intervalIntegrable_iff.mpr hi.integral_prod_left

/-- Integrating the pointwise fundamental theorem of calculus and using Fubini.
The derivative is genuinely `HasDerivAt` on the entire compact interval, and its
space-time integrability is explicit. This supplies time-slice integrability
almost everywhere, the hypothesis needed by the FTC. -/
theorem integral_sub_integral_eq_intervalIntegral_integral_of_integrable_prod
    (ha : Integrable (f a) μ) (hb : Integrable (f b) μ)
    (hd : ∀ x, ∀ t ∈ uIcc a b, HasDerivAt (fun s => f s x) (fprime t x) t)
    (hi : Integrable (Function.uncurry fprime)
      ((volume.restrict (uIoc a b)).prod μ)) :
    (∫ x, f b x ∂μ) - (∫ x, f a x ∂μ) =
      ∫ t in a..b, ∫ x, fprime t x ∂μ := by
  rw [intervalIntegral_integral_swap hi, ← integral_sub hb ha]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with x hx
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (hd x)
    (intervalIntegrable_iff.mpr hx)).symm

/-- A uniform bound on the space L¹ norms of a jointly measurable pointwise
derivative justifies integrating the FTC over space. Endpoint integrability is
explicit, and no common pointwise envelope in space is assumed. -/
theorem integral_sub_integral_eq_intervalIntegral_integral_of_uniform_integral_norm_le
    (ha : Integrable (f a) μ) (hb : Integrable (f b) μ)
    (hd : ∀ x, ∀ t ∈ uIcc a b, HasDerivAt (fun s => f s x) (fprime t x) t)
    (hm : Measurable (Function.uncurry fprime))
    (hi : ∀ t ∈ uIcc a b, Integrable (fprime t) μ)
    (hB : ∀ t ∈ uIcc a b, (∫ x, ‖fprime t x‖ ∂μ) ≤ B) :
    (∫ x, f b x ∂μ) - (∫ x, f a x ∂μ) =
      ∫ t in a..b, ∫ x, fprime t x ∂μ :=
  integral_sub_integral_eq_intervalIntegral_integral_of_integrable_prod ha hb hd
    (integrable_prod_restrict_uIoc_of_uniform_integral_norm_le hm hi hB)

/-- Scalar spelling of the uniform-L¹ FTC identity using absolute values. -/
theorem integral_sub_integral_eq_intervalIntegral_integral_of_uniform_integral_abs_le
    (ha : Integrable (f a) μ) (hb : Integrable (f b) μ)
    (hd : ∀ x, ∀ t ∈ uIcc a b, HasDerivAt (fun s => f s x) (fprime t x) t)
    (hm : Measurable (Function.uncurry fprime))
    (hi : ∀ t ∈ uIcc a b, Integrable (fprime t) μ)
    (hB : ∀ t ∈ uIcc a b, (∫ x, |fprime t x| ∂μ) ≤ B) :
    (∫ x, f b x ∂μ) - (∫ x, f a x ∂μ) =
      ∫ t in a..b, ∫ x, fprime t x ∂μ := by
  apply integral_sub_integral_eq_intervalIntegral_integral_of_uniform_integral_norm_le
    ha hb hd hm hi
  simpa only [Real.norm_eq_abs] using hB

end T2IntegratedDerivative
