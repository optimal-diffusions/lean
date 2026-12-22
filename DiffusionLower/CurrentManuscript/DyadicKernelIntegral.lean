import DiffusionLower.CurrentManuscript.DyadicKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The Appendix O kernel estimate integrated against an actual information
density. The nonnegative weight can be `1` or the squared centered posterior
fluctuation. Integrability of the bounded exponential multipliers is derived.
-/

open MeasureTheory
open scoped BigOperators

namespace DiffusionLower.CurrentManuscript

/-- Summing before integrating gives a tail moment, without a factor for
the number of codebook sizes. This holds for any measure and any integrable
nonnegative weight, hence in particular for the actual posterior law. -/
theorem integrated_dyadic_kernel_localization {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {N : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range N)
    (Z F : α → ℝ) (hZ : Measurable Z) (hF : Integrable F μ) (hF0 : ∀ y, 0 ≤ F y)
    (b I w : ℝ) (hw : 0 ≤ w) (hb : |b| ≤ w / 4)
    (hout : ∀ j ∈ s, w < |j * Real.log 2 - I|) :
    (∑ j ∈ s, ∫ y, Real.exp (-|Z y - (b + j * Real.log 2)|) * F y ∂μ) ≤
      4 * (∫ y in {y | w / 2 < |Z y - I|}, F y ∂μ) +
        4 * Real.exp (-w / 4) * ∫ y, F y ∂μ := by
  classical
  let E : Set α := {y | w / 2 < |Z y - I|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp (hZ.sub_const I))
  have hi (j : ℕ) :
      Integrable (fun y => Real.exp (-|Z y - (b + j * Real.log 2)|) * F y) μ := by
    apply hF.bdd_mul (c := 1) ((Real.continuous_exp.measurable.comp
      ((continuous_abs.measurable.comp (hZ.sub_const _)).neg)).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro y
    change ‖Real.exp (-|Z y - (b + j * Real.log 2)|)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (abs_nonneg _))).trans_eq Real.exp_zero
  have hSum : Integrable (fun y => ∑ j ∈ s,
      Real.exp (-|Z y - (b + j * Real.log 2)|) * F y) μ :=
    integrable_finsetSum s (fun j _ => hi j)
  have hRight : Integrable (fun y => 4 * E.indicator F y +
      (4 * Real.exp (-w / 4)) * F y) μ :=
    ((hF.indicator hE).const_mul 4).add (hF.const_mul _)
  calc
    _ = ∫ y, ∑ j ∈ s, Real.exp (-|Z y - (b + j * Real.log 2)|) * F y ∂μ :=
      (integral_finsetSum s (fun j _ => hi j)).symm
    _ ≤ ∫ y, 4 * E.indicator F y + (4 * Real.exp (-w / 4)) * F y ∂μ := by
      apply integral_mono hSum hRight
      intro y
      dsimp only
      rw [← Finset.sum_mul]
      have h := mul_le_mul_of_nonneg_right
        (dyadic_shifted_kernel_localization s hs b (Z y) I w hw hb hout) (hF0 y)
      simpa only [add_mul, mul_assoc, ite_mul, one_mul, zero_mul,
        Set.indicator_apply, E, Set.mem_ofPred_eq] using h
    _ = _ := by
      rw [integral_add ((hF.indicator hE).const_mul 4) (hF.const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator hE]

/-- The unweighted version controls the discarded-likelihood contribution. -/
theorem integrated_dyadic_kernel_probability {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.range N) (Z : α → ℝ) (hZ : Measurable Z)
    (b I w : ℝ) (hw : 0 ≤ w) (hb : |b| ≤ w / 4)
    (hout : ∀ j ∈ s, w < |j * Real.log 2 - I|) :
    (∑ j ∈ s, ∫ y, Real.exp (-|Z y - (b + j * Real.log 2)|) ∂μ) ≤
      4 * μ.real {y | w / 2 < |Z y - I|} + 4 * Real.exp (-w / 4) := by
  have h := integrated_dyadic_kernel_localization μ s hs Z (fun _ => 1)
    hZ (integrable_const 1) (fun _ => zero_le_one) b I w hw hb hout
  simpa only [mul_one, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, measure_univ, ENNReal.toReal_one, mul_one] using h

end DiffusionLower.CurrentManuscript
