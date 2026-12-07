import SqrtDiffusion.Probability.TotalVariation
import SqrtDiffusion.Probability.HellingerLikelihood

/-!
# Probability TV as half the L¹ density distance

This identifies the event-supremum definition with the manuscript's common-
density normalization and proves the unhalved H² ≤ 2 TV comparison. Equal
probability masses are essential; no claim about unequal-mass finite measures
is made. The common-density helper uses a sigma-finite dominating measure;
canonical P+Q always supplies one for probability laws.
-/

open MeasureTheory

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On probability measures the event-supremum definition is the half-L¹ density formula. -/
theorem totalVariationDistance_eq_integral_abs (P Q ρ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite ρ]
    (hP : P ≪ ρ) (hQ : Q ≪ ρ) :
    totalVariationDistance P Q =
      (∫ x, |(P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal| ∂ρ) / 2 := by
  classical
  let d := fun x ↦ (P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal
  have hd : Integrable d ρ := (integrable_toReal_rnDeriv ρ P).sub (integrable_toReal_rnDeriv ρ Q)
  have hmd : Measurable d := (Measure.measurable_rnDeriv P ρ).ennreal_toReal.sub
    (Measure.measurable_rnDeriv Q ρ).ennreal_toReal
  have hev (s : Set Ω) : (∫ x in s, d x ∂ρ) = P.real s - Q.real s := by
    change (∫ x in s, (P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal ∂ρ) = _
    rw [integral_sub (integrable_toReal_rnDeriv ρ P).integrableOn
      (integrable_toReal_rnDeriv ρ Q).integrableOn,
      Measure.setIntegral_toReal_rnDeriv hP, Measure.setIntegral_toReal_rnDeriv hQ]
  have hz : (∫ x, d x ∂ρ) = 0 := by simpa using hev Set.univ
  change totalVariationDistance P Q = (∫ x, |d x| ∂ρ) / 2
  apply le_antisymm
  · apply totalVariationDistance_le_of_forall
    intro s hs
    have h₁ := abs_integral_le_integral_abs (f := d) (μ := ρ.restrict s)
    have h₂ := abs_integral_le_integral_abs (f := d) (μ := ρ.restrict sᶜ)
    have hsums := integral_add_compl hs hd.abs
    rw [hev s] at h₁
    have hc' : |∫ x in sᶜ, d x ∂ρ| = |P.real s - Q.real s| := by
      rw [setIntegral_compl hs hd, hz, zero_sub, abs_neg, hev s]
    rw [hc'] at h₂
    linarith
  · let A := {x | 0 ≤ d x}
    have hA : MeasurableSet A := measurableSet_le measurable_const hmd
    have hp : (∫ x, (d x)⁺ ∂ρ) = ∫ x in A, d x ∂ρ := by
      rw [← integral_indicator hA]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : 0 ≤ d x
        · simp [A, hx, PosPart.posPart]
        · simp [A, hx, PosPart.posPart, max_eq_right (le_of_not_ge hx)]
    have habs := integral_abs_eq_two_mul_integral_posPart_sub_integral hd
    rw [hz, sub_zero, hp, hev A] at habs
    have hbound := (le_abs_self (P.real A - Q.real A)).trans
      (abs_measureReal_sub_le_totalVariationDistance P Q A hA)
    linarith

/-- The reverse TV-to-Hellinger comparison uses the unhalved convention. -/
theorem squaredHellinger_le_two_mul_totalVariationDistance (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    squaredHellinger P Q ≤ 2 * totalVariationDistance P Q := by
  let ρ := P + Q
  have hP : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hi : Integrable (fun x ↦ |(P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal|) ρ :=
    ((integrable_toReal_rnDeriv ρ P).sub (integrable_toReal_rnDeriv ρ Q)).abs
  have hb : squaredHellinger P Q ≤
      ∫ x, |(P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal| ∂ρ := by
    rw [squaredHellinger_eq_integral P Q ρ hP hQ]
    apply integral_mono_ae (integrable_sq_sub_sqrtDensity P Q ρ) hi
    exact Filter.Eventually.of_forall fun x ↦ by
      have hp := sqrtDensity_nonneg P ρ x
      have hq := sqrtDensity_nonneg Q ρ x
      have hp2 := sqrtDensity_sq P ρ x
      have hq2 := sqrtDensity_sq Q ρ x
      by_cases h : sqrtDensity P ρ x ≤ sqrtDensity Q ρ x
      · have hm := mul_nonneg hp (sub_nonneg.mpr h)
        have ha := neg_le_abs ((P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal)
        nlinarith
      · have hm := mul_nonneg hq (sub_nonneg.mpr (not_le.mp h).le)
        have ha := le_abs_self ((P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal)
        nlinarith
  rw [totalVariationDistance_eq_integral_abs P Q ρ hP hQ]
  linarith

end SqrtDiffusion
