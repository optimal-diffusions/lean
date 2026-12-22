import DiffusionLower.Revision20261203.PreprocessingRatioGradient
import DiffusionLower.Revision20261203.PreprocessingPosteriorEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! The actual large-time proof for the literal dense public reference.
No trace covariance, approximate reference, or heat-time comparison is used. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1000000

variable {m : ℕ}

theorem native_gaussian_smoothing_preserves_second_moment
    (μ : Measure (Euc m)) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (t : ℝ) :
    MemLp id 2 (smoothed μ t) := by
  let G := stdGaussian (Euc m)
  let T : Euc m × Euc m → Euc m := fun p => p.1+Real.sqrt t • p.2
  have hT : Measurable T := by unfold T; fun_prop
  have hg : MemLp id 2 G := IsGaussian.memLp_two_id
  have h1 : MemLp (fun p : Euc m × Euc m => p.1) 2 (μ.prod G) := hμ.comp_fst G
  have h2 : MemLp (fun p : Euc m × Euc m => Real.sqrt t • p.2) 2 (μ.prod G) := by
    change MemLp (Real.sqrt t • (fun p : Euc m × Euc m => id p.2)) 2 (μ.prod G)
    exact (hg.comp_snd μ).const_smul (Real.sqrt t)
  have hJ : MemLp T 2 (μ.prod G) := by
    change MemLp ((fun p : Euc m × Euc m => p.1)+(fun p => Real.sqrt t • p.2)) 2 (μ.prod G)
    exact h1.add h2
  change MemLp id 2 ((μ.prod G).map T)
  exact (memLp_map_measure_iff (μ:=μ.prod G) (f:=T) (g:=id)
    measurable_id.aestronglyMeasurable hT.aemeasurable).2 hJ

def nativeDiffuseDirichlet (μ ν : Measure (Euc m)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (smoothedDensity μ t x) *
    ENNReal.ofReal (‖fderiv ℝ (nativeDensityRatio μ ν t) x‖^2)

theorem true_labeled_reference_highTime_dirichlet {m : ℕ} (hm : 1 ≤ m)
    (ν : Measure (Euc m)) [IsProbabilityMeasure ν] {T t : ℝ} (hT : 0 < T) (ht : 2*T ≤ t)
    (hY : MemLp id 2 (smoothed (Cloud.Revised.reference m) T))
    (hZ : MemLp id 2 (smoothed ν T))
    (hE : MemLp (fun y => nativeDensityRatio (Cloud.Revised.reference m) ν T y-1) 2
      (smoothed (Cloud.Revised.reference m) T)) :
    ENNReal.ofReal t * nativeDiffuseDirichlet (Cloud.Revised.reference m) ν t ≤
      2*nativeRatioEnergy (Cloud.Revised.reference m) ν T := by
  let μ := Cloud.Revised.reference m
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let P := smoothed μ T
  let Q := smoothed ν T
  let _ := isProbabilityMeasure_smoothed μ T
  let _ := isProbabilityMeasure_smoothed ν T
  let s := t-T
  let f := nativeDensityRatio μ ν T
  have hTS : T < t := lt_of_lt_of_le (by linarith) ht
  have hs : 0 < s := sub_pos.2 hTS
  have ht0 : 0 < t := hT.trans hTS
  have h2s : t ≤ 2*s := by unfold s; linarith
  have hF : Measurable f := nativeDensityRatio_measurable μ ν T
  have hF0 (y : Euc m) : 0 ≤ f y := div_nonneg
    (Dense.PhysicalChannel.smoothedDensity_pos ν hT y).le
    (Dense.PhysicalChannel.smoothedDensity_pos μ hT y).le
  have hQ : Q=P.withDensity (fun y => ENNReal.ofReal (f y)) :=
    (actual_smoothed_change_density μ ν hT).symm
  have hDen (x : Euc m) : smoothedDensity P s x=smoothedDensity μ t x := by
    rw [actual_density_after_two_smoothings μ hT hs x,show T+s=t by dsimp [s]; ring]
  have hEq : nativeDensityRatio μ ν t=nativeDensityRatio P Q s := by
    funext y
    unfold nativeDensityRatio
    rw [hDen,actual_density_after_two_smoothings ν hT hs y,show T+s=t by dsimp [s]; ring]
  have hLocal (x : Euc m) :
      t * ‖fderiv ℝ (nativeDensityRatio μ ν t) x‖^2 ≤
        2*(∫ y, (f y-1)^2 ∂Dense.PhysicalChannel.posterior P s x) := by
    have hNorm : ‖fderiv ℝ (nativeDensityRatio μ ν t) x‖=‖nativeRatioGradient P Q s x‖ := by
      rw [hEq,(nativeDensityRatio_hasFDerivAt P Q hY hZ hs x).fderiv]
      exact (toDual ℝ (Euc m)).norm_map _
    have h := native_ratio_gradient_posterior_energy P Q f hF hF0 hQ hY hE hs x
      (actual_smoothed_reference_posterior_covariance hm hT hTS x)
    rw [hNorm]
    calc
      _ ≤ (2*s)*‖nativeRatioGradient P Q s x‖^2 := mul_le_mul_of_nonneg_right h2s (sq_nonneg _)
      _ = 2*(s*‖nativeRatioGradient P Q s x‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  have hh (x : Euc m) :
      ENNReal.ofReal t * ENNReal.ofReal (‖fderiv ℝ (nativeDensityRatio μ ν t) x‖^2) ≤
      2*(∫⁻ y, ENNReal.ofReal ((f y-1)^2) ∂Dense.PhysicalChannel.posterior P s x) := by
    have hL : MemLp (fun y => f y-1) 2 (Dense.PhysicalChannel.posterior P s x) :=
      actual_gaussian_posterior_memLp P hs x hE
    rw [← ENNReal.ofReal_mul ht0.le,← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq
      (Filter.Eventually.of_forall (fun y => sq_nonneg (f y-1)))]
    refine (ENNReal.ofReal_le_ofReal (hLocal x)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  unfold nativeDiffuseDirichlet nativeRatioEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ x, 2*(ENNReal.ofReal (smoothedDensity P s x)*
        (∫⁻ y, ENNReal.ofReal ((f y-1)^2) ∂Dense.PhysicalChannel.posterior P s x)) := by
      apply lintegral_mono
      intro x
      let a := ENNReal.ofReal (smoothedDensity μ t x)
      let b := ENNReal.ofReal (‖fderiv ℝ (nativeDensityRatio μ ν t) x‖^2)
      let c := ∫⁻ y, ENNReal.ofReal ((f y-1)^2) ∂Dense.PhysicalChannel.posterior P s x
      change ENNReal.ofReal t*(a*b) ≤ 2*(ENNReal.ofReal (smoothedDensity P s x)*c)
      rw [hDen x]
      change ENNReal.ofReal t*(a*b) ≤ 2*(a*c)
      calc
        _ = a*(ENNReal.ofReal t*b) := by ac_rfl
        _ ≤ a*(2*c) := mul_le_mul' le_rfl (hh x)
        _ = _ := by ac_rfl
    _ = 2*(∫⁻ y, ENNReal.ofReal ((f y-1)^2) ∂P) := by
      rw [lintegral_const_mul' _ _ (by norm_num)]
      have hM : Measurable (fun y => ENNReal.ofReal ((f y-1)^2)) :=
        ((hF.sub measurable_const).pow_const 2).ennreal_ofReal
      exact congrArg (fun w : ℝ≥0∞ => 2*w)
        (actual_gaussian_posterior_disintegration P hs _ hM)
    _ = _ := by
      have hMeas : Measurable (fun x => ENNReal.ofReal (smoothedDensity μ T x)) :=
        ((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
          (show Measurable (fun x : Euc m => (T,x)) by fun_prop)).ennreal_ofReal
      have hFM : Measurable (fun y => ENNReal.ofReal ((f y-1)^2)) :=
        ((hF.sub measurable_const).pow_const 2).ennreal_ofReal
      unfold P
      rw [Dense.PhysicalChannel.smoothed_eq_withDensity μ hT,
        lintegral_withDensity_eq_lintegral_mul _ hMeas hFM]
      rfl


theorem finite_ratio_energy_memLp (μ ν : Measure (Euc m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (h : nativeRatioEnergy μ ν t ≠ ∞) :
    MemLp (fun y => nativeDensityRatio μ ν t y-1) 2 (smoothed μ t) := by
  let f := fun y => nativeDensityRatio μ ν t y-1
  let g := fun y => ENNReal.ofReal (smoothedDensity μ t y)
  have hf : Measurable f := (nativeDensityRatio_measurable μ ν t).sub measurable_const
  have hg : Measurable g :=
    ((Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
      (show Measurable (fun y : Euc m => (t,y)) by fun_prop)).ennreal_ofReal
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  apply (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => sq_nonneg (f y)))).1
  rw [Dense.PhysicalChannel.smoothed_eq_withDensity μ ht,
    lintegral_withDensity_eq_lintegral_mul _ hg (hf.pow_const 2).ennreal_ofReal]
  exact h
end
end DiffusionLower.Revision20261203
