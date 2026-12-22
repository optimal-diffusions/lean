import DiffusionLower.Revision20261203.PreprocessingSineAmbientMoment
import DiffusionLower.Revision20261203.PreprocessingSineActualLabelScore
import DiffusionLower.Revision20261203.PreprocessingRatioGradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The constant used by the real query oracle is the exact score of
the reference. On the native ambient space the log density ratio has
gradient exactly equal to the target-minus-reference score, so losing
the label correction can be charged in the actual score norm. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1400000
variable {r : ℕ}

theorem exact_standardGaussian_reference_score {t : ℝ} (ht : 0<t) (z : Euc r) :
    exactScore (stdGaussian (Euc r)) t z = (-1/(1+t)) • z := by
  let G := stdGaussian (Euc r)
  let a := 1/(1+t)
  let s := sqrt (t/(1+t))
  let f : Euc r → Euc r := fun g => a • z+s • g
  have hf : Measurable f := by unfold f; fun_prop
  have hI : Integrable id G := IsGaussian.integrable_id
  have hN : Integrable (fun x => s • x) G := hI.smul s
  have hA : Dense.PhysicalChannel.posteriorMean G t z=a • z := by
    unfold Dense.PhysicalChannel.posteriorMean
    rw [native_gaussian_reference_bridge ht]
    change (∫ g, g ∂G.map f)=_
    have hi : AEStronglyMeasurable (fun g : Euc r => g) (G.map f) := aestronglyMeasurable_id
    rw [integral_map hf.aemeasurable hi]
    change (∫ g, a • z+s • g ∂G)=_
    rw [integral_add (integrable_const _) hN,integral_const,probReal_univ,one_smul,
      integral_smul,integral_id_stdGaussian,smul_zero,add_zero]
  rw [Dense.PhysicalChannel.exactScore_eq G IsGaussian.memLp_two_id ht z,hA,
    show a • z-z=(a-1) • z by rw [sub_smul,one_smul],smul_smul]
  congr 1
  unfold a
  field_simp [ht.ne',show 1+t≠0 by positivity]
  ring

theorem physical_sine_log_ratio_fderiv_is_score_difference {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (z : Euc (r+1)) :
    HasFDerivAt (fun y => log (nativeDensityRatio (stdGaussian (Euc (r+1)))
      (physicalSinePrior h sg w) t y))
      (innerSL ℝ (exactScore (physicalSinePrior h sg w) t z-(-1/(1+t)) • z)) z := by
  let G := stdGaussian (Euc (r+1))
  let P := physicalSinePrior h sg w
  let _ : IsProbabilityMeasure P := physicalSinePrior_probability hh sg w
  have hP : MemLp id 2 P := physicalSinePrior_memLp hh sg w
  have hG : MemLp id 2 G := IsGaussian.memLp_two_id
  let a := nativeDensityRatio G P t z
  have ha : 0<a := div_pos (Dense.PhysicalChannel.smoothedDensity_pos P ht z)
    (Dense.PhysicalChannel.smoothedDensity_pos G ht z)
  have hF := nativeDensityRatio_hasFDerivAt G P hG hP ht z
  have H := (hasDerivAt_log ha.ne').hasFDerivAt.comp z hF
  change HasFDerivAt (fun y => log (nativeDensityRatio G P t y)) _ z
  rw [← exact_standardGaussian_reference_score ht z,
    Dense.PhysicalChannel.exactScore_eq G hG ht z,Dense.PhysicalChannel.exactScore_eq P hP ht z]
  convert H using 1
  · rfl
  · ext v : 1
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul,nativeRatioGradient,innerSL_apply_apply,inner_sub_left,real_inner_smul_left]
    change _= (a/t)*_ * a⁻¹
    field_simp [ht.ne',ha.ne']
    ring

end
end DiffusionLower.Revision20261203
