import DiffusionLower.CurrentManuscript.PreprocessingAllVariance

/-! The current dense local score error discharges the actual all-positive routed-oracle hypothesis. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Dense.Revised

theorem current_preprocessing_dense_local_energy {m : ℕ} (hm : 4 ≤ m)
    (hD : 8*Real.log 2 ≤ κ*(m:ℝ))
    (hdecay : 128*(m:ℝ)^2*(2:ℝ)^(-3*(m:ℝ)/16) ≤ 1)
    (C : Book m (cloudCount κ m)) {β K A : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ m:ℝ)/4) ≤ β) (hK : 1 ≤ K) (hA : A₀ ≤ A)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal
      (‖oracle C β K (budget m A β K) t x-exactScore (prior C β) t x‖^2)
      ∂smoothed (prior C β) t) ≤ ENNReal.ofReal (17*budget m A β K) := by
  rw [Cloud.Revised.normalized_lintegral_error_eq _ _ ht.le
    (integrable_oracle_error (by omega) (cloudCount_pos kappa_pos hD) C
      hβ.le hβ' (zero_lt_one.trans_le hK) ht _)]
  apply ENNReal.ofReal_le_ofReal
  have hh := dense_energy_calibrated hm hD hdecay C hβ hβ' hβ0 hK hA t ht
  convert hh using 1
  unfold budget
  ring

end DiffusionLower.CurrentManuscript
