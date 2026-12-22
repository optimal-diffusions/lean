import DiffusionLower.Cloud.RevisedInformation
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Equation (2.7) on the exact revised posterior, in the original orientation. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace DiffusionLower.Cloud.Revised

theorem ae_llr_posterior_eq_information {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) :
    llr (posterior m t x) (reference m) =ᵐ[posterior m t x] information m t x := by
  let _ := isProbabilityMeasure_reference (show 0 < m by omega)
  let f := fun y => ENNReal.ofReal (likelihood m t x y)
  have hμ : posterior m t x = (reference m).withDensity f := posterior_eq_withDensity ht hm x
  have hmeas : Measurable f := (continuous_likelihood m t x).measurable.ennreal_ofReal
  have hRN := Measure.rnDeriv_withDensity (reference m) hmeas
  rw [← hμ] at hRN
  have hAC : posterior m t x ≪ reference m := by
    rw [hμ]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hAC.ae_le hRN] with y hy
  rw [llr,hy]
  change Real.log (ENNReal.ofReal (likelihood m t x y)).toReal = _
  rw [ENNReal.toReal_ofReal (likelihood_pos hm ht x y).le]
  rfl

theorem posterior_information_toReal_klDiv {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) :
    (klDiv (posterior m t x) (reference m)).toReal =
      ∫ y, information m t x y ∂posterior m t x := by
  let _ := isProbabilityMeasure_reference (show 0 < m by omega)
  let _ := isProbabilityMeasure_posterior ht hm x
  have hAC : posterior m t x ≪ reference m := by
    rw [posterior_eq_withDensity ht hm x]
    exact withDensity_absolutelyContinuous _ _
  have hAE := ae_llr_posterior_eq_information hm ht x
  have hi : Integrable (llr (posterior m t x) (reference m)) (posterior m t x) :=
    (integrable_congr hAE).mpr (integrable_information_posterior hm ht x)
  have hn := integral_llr_add_sub_measure_univ_nonneg hAC hi
  rw [klDiv_of_ac_of_integrable hAC hi, ENNReal.toReal_ofReal hn]
  rw [probReal_univ,probReal_univ,add_sub_cancel_right,integral_congr_ae hAE]

end DiffusionLower.Cloud.Revised
