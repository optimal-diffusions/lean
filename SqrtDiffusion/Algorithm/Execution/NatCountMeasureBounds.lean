import SqrtDiffusion.Algorithm.Execution.DispatchCountIntegrals

/-! # Measure and ordinary expectation bounds for finite natural counts -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable (f : X → ℕ) (hf : Measurable f)

include hf in
theorem natCount_measure_pos_le_lintegral :
    μ {x | 0 < f x} ≤ ∫⁻ x, (f x : ℝ≥0∞) ∂μ := by
  have hs : MeasurableSet {x | 0 < f x} := hf (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | 0 < n})
  rw [← lintegral_indicator_one hs]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ {x | 0 < f x}
  · rw [Set.indicator_of_mem hx]
    change (1 : ℝ≥0∞) ≤ (f x : ℝ≥0∞)
    exact_mod_cast (Nat.succ_le_iff.mpr hx)
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

theorem natCount_lintegral_le (b : ℝ) (h : ∀ᵐ x ∂μ, (f x : ℝ) ≤ b) :
    (∫⁻ x, (f x : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal b * μ Set.univ := by
  calc
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal b ∂μ := lintegral_mono_ae (h.mono fun x hx => by
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hx)
    _ = _ := lintegral_const _

include hf in
theorem natCount_integrable [IsFiniteMeasure μ] (b : ℝ) (h : ∀ᵐ x ∂μ, (f x : ℝ) ≤ b) :
    Integrable (fun x => (f x : ℝ)) μ := by
  have hm : Measurable (fun x => (f x : ℝ)) := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hf
  apply (integrable_const b).mono' hm.aestronglyMeasurable
  exact h.mono fun x hx => by simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hx

theorem natCount_lintegral_ne_top [IsFiniteMeasure μ] (b : ℝ) (h : ∀ᵐ x ∂μ, (f x : ℝ) ≤ b) :
    (∫⁻ x, (f x : ℝ≥0∞) ∂μ) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ))
    (natCount_lintegral_le μ f b h)

include hf in
theorem natCount_integral_eq_toReal :
    (∫ x, (f x : ℝ) ∂μ) = (∫⁻ x, (f x : ℝ≥0∞) ∂μ).toReal := by
  have hm : Measurable (fun x => (f x : ℝ)) := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hf
  simpa only [ENNReal.ofReal_natCast] using
    integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun x => Nat.cast_nonneg (f x)) hm.aestronglyMeasurable

include hf in
/-- A finite nonnegative-integral estimate converts to the ordinary real expectation. -/
theorem natCount_integral_le_mul (g : X → ℕ) (hg : Measurable g) (β : ℝ) (hβ : 0 ≤ β)
    (hgfin : (∫⁻ x, (g x : ℝ≥0∞) ∂μ) ≠ ∞)
    (h : (∫⁻ x, (f x : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal β * ∫⁻ x, (g x : ℝ≥0∞) ∂μ) :
    (∫ x, (f x : ℝ) ∂μ) ≤ β * ∫ x, (g x : ℝ) ∂μ := by
  rw [natCount_integral_eq_toReal μ f hf, natCount_integral_eq_toReal μ g hg]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgfin) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ] using ht

end SqrtDiffusion.Algorithm.Execution
