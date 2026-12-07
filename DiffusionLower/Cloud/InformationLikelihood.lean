import DiffusionLower.Cloud.InformationReferenceEnergy

/-! # Actual posterior likelihood and its centered energy decomposition -/

open MeasureTheory ProbabilityTheory Metric Set
open OAI.LeanBlast.KLS
open scoped ENNReal Topology

namespace DiffusionLower.Cloud
noncomputable section
variable {m : ℕ}

/-- The observation-dependent constant in the actual information variable. -/
def informationConstant (m : ℕ) (t : ℝ) (x : Euc m) : ℝ :=
  Real.log ((2 * Real.pi * t) ^ (-(m : ℝ) / 2)) -
    ‖x‖ ^ 2 / (2 * (1 + t)) - Real.log (Dense.referenceDensity m t x)

/-- The actual information variable is the difference of the quadratic reference
and posterior energies, plus an observation-dependent constant. -/
theorem information_eq_energies (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x y : Euc m) :
    Dense.information m t x y =
      -gaussPotential (postCenter t x) (postScale t) y + referenceEnergy y +
        informationConstant m t x := by
  have hK : 0 < (2 * Real.pi * t) ^ (-(m : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [Dense.information, Real.log_div (gaussianKernel_pos ht _).ne'
    (Dense.referenceDensity_pos hm ht x).ne', gaussianKernel,
    Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hs := gauss_likelihood_square ht x y
  dsimp [referenceEnergy, informationConstant]
  linarith

theorem integrable_information_posterior (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) : Integrable (Dense.information m t x) (posterior m t x) := by
  rw [posterior_eq_ballCond ht hm]
  apply integrable_continuous_ballCond (postScale_pos ht)
    (by positivity : 0 < 3 * Real.sqrt (m : ℝ)) _
  exact (Dense.contDiff_information hm ht x).continuous

theorem centered_information_eq_energies (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x y : Euc m) :
    Dense.information m t x y - ∫ z, Dense.information m t x z ∂posterior m t x =
      -(gaussPotential (postCenter t x) (postScale t) y -
          ∫ z, gaussPotential (postCenter t x) (postScale t) z ∂posterior m t x) +
        (referenceEnergy y - ∫ z, referenceEnergy z ∂posterior m t x) := by
  let := isProbabilityMeasure_posterior ht hm x
  have hV : Integrable (gaussPotential (postCenter t x) (postScale t)) (posterior m t x) := by
    rw [posterior_eq_ballCond ht hm]
    apply integrable_continuous_ballCond (postScale_pos ht)
      (by positivity : 0 < 3 * Real.sqrt (m : ℝ)) _
    exact (contDiff_gaussPotential _ _).continuous
  have hF : Integrable (referenceEnergy (m := m)) (posterior m t x) := by
    rw [posterior_eq_ballCond ht hm]
    apply integrable_continuous_ballCond (postScale_pos ht)
      (by positivity : 0 < 3 * Real.sqrt (m : ℝ)) _
    exact contDiff_referenceEnergy.continuous
  have hi : (∫ z, Dense.information m t x z ∂posterior m t x) =
      -(∫ z, gaussPotential (postCenter t x) (postScale t) z ∂posterior m t x) +
        (∫ z, referenceEnergy z ∂posterior m t x) + informationConstant m t x := by
    simp_rw [information_eq_energies hm ht x]
    have hVneg : Integrable (fun z => -gaussPotential (postCenter t x) (postScale t) z)
        (posterior m t x) := hV.neg
    have hVF : Integrable (fun z => -gaussPotential (postCenter t x) (postScale t) z +
        referenceEnergy z) (posterior m t x) := hVneg.add hF
    rw [integral_add hVF (integrable_const _), integral_add hVneg hF, integral_neg]
    simp
  rw [hi, information_eq_energies hm ht x y]
  ring

end
end DiffusionLower.Cloud
