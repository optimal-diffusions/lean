import DiffusionLower.Revision20261203.PreprocessingPosteriorBasic

/-! H(t) is a genuine contraction of the physical smoothed density ratio,
with respect to the actual labeled public reference. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m : ℕ}
local notation "Pst" => Dense.PhysicalChannel.posterior
local notation "pos" => Dense.PhysicalChannel.smoothedDensity_pos

def nativeDensityRatio (μ ν : Measure (Euc m)) (t : ℝ) (x : Euc m) : ℝ :=
  smoothedDensity ν t x / smoothedDensity μ t x

theorem nativeDensityRatio_measurable (μ ν : Measure (Euc m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) : Measurable (nativeDensityRatio μ ν t) := by
  unfold nativeDensityRatio
  have h : Measurable (fun x : Euc m => (t,x)) := by fun_prop
  exact ((Dense.PhysicalChannel.measurable_smoothedDensity ν).comp h).div
    ((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp h)

theorem actual_smoothed_change_density (μ ν : Measure (Euc m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) :
    (smoothed μ t).withDensity (fun x => ENNReal.ofReal (nativeDensityRatio μ ν t x)) =
      smoothed ν t := by
  rw [Dense.PhysicalChannel.smoothed_eq_withDensity μ ht,
    Dense.PhysicalChannel.smoothed_eq_withDensity ν ht,← withDensity_mul]
  · congr 1
    funext x
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (pos μ ht x).le]
    congr 1
    unfold nativeDensityRatio
    field_simp [(pos μ ht x).ne']
  · exact ((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
      (show Measurable (fun x : Euc m => (t,x)) by fun_prop)).ennreal_ofReal
  · exact (nativeDensityRatio_measurable μ ν t).ennreal_ofReal

theorem nativeDensityRatio_after_time (μ ν : Measure (Euc m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (x : Euc m) :
    nativeDensityRatio μ ν (T+s) x =
      ∫ y, nativeDensityRatio μ ν T y ∂Pst (smoothed μ T) s x := by
  let _ := isProbabilityMeasure_smoothed μ T
  have H := actual_gaussian_ratio_eq_posterior_mean (smoothed μ T) (nativeDensityRatio μ ν T)
    (nativeDensityRatio_measurable μ ν T)
    (fun y => div_nonneg (pos ν hT y).le (pos μ hT y).le) hs x
  rw [actual_smoothed_change_density μ ν hT,actual_density_after_two_smoothings ν hT hs x,
    actual_density_after_two_smoothings μ hT hs x] at H
  exact H

def nativeRatioEnergy (μ ν : Measure (Euc m)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (smoothedDensity μ t x) * ENNReal.ofReal ((nativeDensityRatio μ ν t x-1)^2)

end
end DiffusionLower.Revision20261203
