import DiffusionLower.Revision20261203.PreprocessingPosteriorEnergy
import DiffusionLower.Revision20261203.PreprocessingRatioBasic

/-! H(t) is a genuine contraction of the physical smoothed density ratio,
with respect to the actual labeled public reference. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m : ℕ}
local notation "Pst" => Dense.PhysicalChannel.posterior
local notation "pos" => Dense.PhysicalChannel.smoothedDensity_pos


theorem nativeRatioEnergy_contraction (μ ν : Measure (Euc m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (hL2 : MemLp (fun y => nativeDensityRatio μ ν T y-1) 2 (smoothed μ T)) :
    nativeRatioEnergy μ ν (T+s) ≤ nativeRatioEnergy μ ν T := by
  let f := fun y => nativeDensityRatio μ ν T y-1
  let R := smoothed μ T
  let _ := isProbabilityMeasure_smoothed μ T
  have hFm : Measurable f := (nativeDensityRatio_measurable μ ν T).sub measurable_const
  have hp (x : Euc m) :
      ENNReal.ofReal ((nativeDensityRatio μ ν (T+s) x-1)^2) ≤
      ∫⁻ y, ENNReal.ofReal ((f y)^2) ∂Pst R s x := by
    let P := Pst R s x
    let _ := Dense.PhysicalChannel.isProbabilityMeasure_posterior R s x
    have hF : MemLp f 2 P := actual_gaussian_posterior_memLp R hs x hL2
    have hC : Integrable (nativeDensityRatio μ ν T) P := by
      exact ((hF.add (memLp_const (1:ℝ))).integrable (by norm_num : (1:ℝ≥0∞)≤2)).congr
        (Filter.Eventually.of_forall (fun y => by simp [f]))
    have hI : (∫ y, f y ∂P)=nativeDensityRatio μ ν (T+s) x-1 := by
      unfold f
      rw [integral_sub hC (integrable_const _),nativeDensityRatio_after_time μ ν hT hs x]
      simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
      rfl
    have hE := variance_nonneg f P
    rw [variance_eq_sub hF,hI,sub_nonneg] at hE
    rw [← ofReal_integral_eq_lintegral_ofReal hF.integrable_sq
      (Filter.Eventually.of_forall (fun y => sq_nonneg (f y)))]
    exact ENNReal.ofReal_le_ofReal hE
  unfold nativeRatioEnergy
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (smoothedDensity R s x) *
        (∫⁻ y, ENNReal.ofReal ((f y)^2) ∂Pst R s x) ∂volume := by
      apply lintegral_mono
      intro x
      have he : smoothedDensity R s x=smoothedDensity μ (T+s) x :=
        actual_density_after_two_smoothings μ hT hs x
      change ENNReal.ofReal (smoothedDensity μ (T+s) x) *
        ENNReal.ofReal ((nativeDensityRatio μ ν (T+s) x-1)^2) ≤
        ENNReal.ofReal (smoothedDensity R s x) *
          (∫⁻ y, ENNReal.ofReal ((f y)^2) ∂Pst R s x)
      rw [he]
      exact mul_le_mul' le_rfl (hp x)
    _ = ∫⁻ y, ENNReal.ofReal ((f y)^2) ∂R :=
      actual_gaussian_posterior_disintegration R hs _ (hFm.pow_const 2).ennreal_ofReal
    _ = _ := by
      unfold R
      rw [Dense.PhysicalChannel.smoothed_eq_withDensity μ hT,
        lintegral_withDensity_eq_lintegral_mul _ _ (hFm.pow_const 2).ennreal_ofReal]
      · rfl
      · exact ((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
          (show Measurable (fun y : Euc m => (T,y)) by fun_prop)).ennreal_ofReal

end
end DiffusionLower.Revision20261203
