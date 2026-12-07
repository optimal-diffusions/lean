import SqrtDiffusion.Probability.MeasurableEntropyLimit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Relative entropy from a single event

Source: `main_lower.tex`, Corollary `lem:reference-kl`, Section 2.3.

The source corollary bounds both relative entropies by the binary relative
entropy `kl(a,b)` of the event probabilities, using data processing through the
event indicator together with joint convexity of `kl`, and then specializes to
`b ≤ a/2` through `kl(a,a/2) ≥ (log 2 - 1/2) a` and
`kl(a/2,a) ≥ (1 - log 2) a / 2`.

Here we prove the specialized form directly, from the bounded exponential test
`SqrtDiffusion.Probability.bounded_exp_test_le_klDiv` applied to `±1_E`.  This
is the Donsker-Varadhan bound at a single constant test, so it needs neither the
binary divergence nor its convexity.  It gives, for `Q.real E ≤ P.real E / 2`,

* `P.real E * (1 - (e-1)/2) ≤ klDiv P Q`, and
* `P.real E * (1 - e⁻¹ - 1/2) ≤ klDiv Q P`,

both of which exceed `P.real E / 8`.  The source hypothesis `b ≤ a/2` is
retained verbatim; only the absolute constant differs, `1/8` here against
`(1 - log 2)/2` in the source.  Every use of the corollary downstream takes
that constant as an unspecified absolute constant.
-/

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace DiffusionLower

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- `exp ∘ (c • 1_E) - 1` is again an indicator. -/
private theorem exp_indicator_sub_one (E : Set Ω) (c : ℝ) (x : Ω) :
    Real.exp (E.indicator (fun _ => c) x) - 1
      = E.indicator (fun _ => Real.exp c - 1) x := by
  by_cases hx : x ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]

/-- The forward Donsker-Varadhan bound at the test `1_E`. -/
theorem measureReal_sub_le_klDiv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set Ω} (hE : MeasurableSet E) :
    ENNReal.ofReal (P.real E - (Real.exp 1 - 1) * Q.real E) ≤ klDiv P Q := by
  have hmeas : Measurable (E.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hE
  have hbound : ∀ x, ‖E.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  have h := SqrtDiffusion.Probability.bounded_exp_test_le_klDiv P Q
    (E.indicator (fun _ => (1 : ℝ))) hmeas 1 hbound
  have hP : (∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂P) = P.real E := by
    rw [integral_indicator_const _ hE, smul_eq_mul, mul_one]
  have hQ : (∫ x, (Real.exp (E.indicator (fun _ => (1 : ℝ)) x) - 1) ∂Q)
      = (Real.exp 1 - 1) * Q.real E := by
    simp_rw [exp_indicator_sub_one E 1]
    rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]
  rwa [hP, hQ] at h

/-- The reverse Donsker-Varadhan bound at the test `-1_E`. -/
theorem measureReal_sub_le_klDiv_symm (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set Ω} (hE : MeasurableSet E) :
    ENNReal.ofReal ((1 - Real.exp (-1)) * P.real E - Q.real E) ≤ klDiv Q P := by
  have hmeas : Measurable (E.indicator (fun _ => (-1 : ℝ))) :=
    measurable_const.indicator hE
  have hbound : ∀ x, ‖E.indicator (fun _ => (-1 : ℝ)) x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  have h := SqrtDiffusion.Probability.bounded_exp_test_le_klDiv Q P
    (E.indicator (fun _ => (-1 : ℝ))) hmeas 1 hbound
  have hQ : (∫ x, E.indicator (fun _ => (-1 : ℝ)) x ∂Q) = -Q.real E := by
    rw [integral_indicator_const _ hE, smul_eq_mul, mul_neg, mul_one]
  have hP : (∫ x, (Real.exp (E.indicator (fun _ => (-1 : ℝ)) x) - 1) ∂P)
      = (Real.exp (-1) - 1) * P.real E := by
    simp_rw [exp_indicator_sub_one E (-1)]
    rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]
  rw [hQ, hP] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

private theorem exp_one_lt : Real.exp 1 < 2.75 := by
  have := Real.exp_one_lt_d9
  linarith

private theorem inv_exp_one_lt : Real.exp (-1) < 0.375 := by
  have h : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg]
  rw [inv_lt_comm₀ hpos (by norm_num)]
  linarith

/-- **`lem:reference-kl`, specialized.**  If a measurable event carries `P`-mass
at least `a` and at most half that much `Q`-mass, then `a/8` bounds both
relative entropies between `P` and `Q`. -/
theorem event_mass_le_klDiv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set Ω} (hE : MeasurableSet E) {a : ℝ} (ha : 0 ≤ a)
    (hP : a ≤ P.real E) (hQ : Q.real E ≤ a / 2) :
    ENNReal.ofReal (a / 8) ≤ klDiv P Q := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (measureReal_sub_le_klDiv P Q hE)
  have h1 : (Real.exp 1 - 1) * Q.real E ≤ (Real.exp 1 - 1) * (a / 2) := by
    have : (0 : ℝ) ≤ Real.exp 1 - 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    exact mul_le_mul_of_nonneg_left hQ this
  have h2 := exp_one_lt
  nlinarith

/-- **`lem:reference-kl`, specialized, reverse direction.** -/
theorem event_mass_le_klDiv_symm (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set Ω} (hE : MeasurableSet E) {a : ℝ} (ha : 0 ≤ a)
    (hP : a ≤ P.real E) (hQ : Q.real E ≤ a / 2) :
    ENNReal.ofReal (a / 8) ≤ klDiv Q P := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (measureReal_sub_le_klDiv_symm P Q hE)
  have hc : (0 : ℝ) ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 0.375 := inv_exp_one_lt
    linarith
  have h1 : (1 - Real.exp (-1)) * a ≤ (1 - Real.exp (-1)) * P.real E :=
    mul_le_mul_of_nonneg_left hP hc
  have h2 : Real.exp (-1) < 0.375 := inv_exp_one_lt
  nlinarith

end DiffusionLower
