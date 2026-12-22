import SqrtDiffusion.Probability.KernelHellinger
import SqrtDiffusion.Probability.TotalVariationDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! The two conditional losses in Remark 3.8 are measurable, bounded
functions of complete saved history. An almost-sure uniform
per-instance bound can therefore be averaged against the actual hard
family without any extra measurability assumption on a sampler. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1500000

variable {H X R : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace R]

theorem measurable_conditional_TV_kernel [MeasurableSpace.CountableOrCountablyGenerated H X]
    (P Q : Kernel H X) [IsMarkovKernel P] [IsMarkovKernel Q] :
    Measurable (fun h => totalVariationDistance (P h) (Q h)) := by
  let f : H → X → ℝ := fun h x => |(Kernel.rnDeriv P (P+Q) h x).toReal-
    (Kernel.rnDeriv Q (P+Q) h x).toReal|
  have hf : Measurable (Function.uncurry f) := continuous_abs.measurable.comp
    ((Kernel.measurable_rnDeriv P (P+Q)).ennreal_toReal.sub (Kernel.measurable_rnDeriv Q (P+Q)).ennreal_toReal)
  have hm : Measurable (fun h => (∫ x, f h x ∂(P+Q) h)/2) :=
    ((hf.stronglyMeasurable.integral_kernel_prod_right).measurable).div_const 2
  convert hm using 1
  ext h
  rw [totalVariationDistance_eq_integral_abs (P h) (Q h) ((P+Q) h)
    (by rw [add_apply]; exact Measure.AbsolutelyContinuous.rfl.add_right (Q h))
    (by rw [add_apply]; exact Measure.AbsolutelyContinuous.rfl.add_right' (P h))]
  congr 1
  apply integral_congr_ae
  have hP := Kernel.rnDeriv_eq_rnDeriv_measure (κ:=P) (η:=P+Q) (a:=h)
  have hQ := Kernel.rnDeriv_eq_rnDeriv_measure (κ:=Q) (η:=P+Q) (a:=h)
  filter_upwards [hP,hQ] with x hp hq
  simp only [f,hp,hq]

theorem integrable_conditional_TV_kernel [MeasurableSpace.CountableOrCountablyGenerated H X]
    (ν : Measure H) [IsFiniteMeasure ν] (P Q : Kernel H X) [IsMarkovKernel P] [IsMarkovKernel Q] :
    Integrable (fun h => totalVariationDistance (P h) (Q h)) ν := by
  apply Integrable.of_bound (measurable_conditional_TV_kernel P Q).aestronglyMeasurable 1
  filter_upwards [] with h
  rw [Real.norm_eq_abs,abs_of_nonneg (totalVariationDistance_nonneg _ _)]
  exact totalVariationDistance_le_one _ _

theorem integrable_conditional_ordinary_Hellinger_kernel [MeasurableSpace.CountableOrCountablyGenerated H X]
    (ν : Measure H) [IsFiniteMeasure ν] (P Q : Kernel H X) [IsMarkovKernel P] [IsMarkovKernel Q] :
    Integrable (fun h => Real.sqrt (squaredHellinger (P h) (Q h))) ν := by
  apply Integrable.of_bound (measurable_squaredHellinger_kernel P Q).sqrt.aestronglyMeasurable 2
  filter_upwards [] with h
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (squaredHellinger_le_two _ _)).trans (by norm_num)

theorem expectation_over_hard_family_from_per_instance (μ : Measure H) (ν : Measure R)
    [IsProbabilityMeasure μ] [SFinite ν] (f : H × R → ℝ)
    (hF : Integrable f (μ.prod ν)) {b : ℝ}
    (hb : ∀ᵐ h ∂μ, (∫ z, f (h,z) ∂ν)≤b) :
    (∫ z, f z ∂(μ.prod ν))≤b := by
  rw [integral_prod _ hF]
  have H := integral_mono_ae hF.integral_prod_left (integrable_const b) hb
  simpa only [integral_const,probReal_univ,one_smul] using H

theorem paid_over_hard_family_from_per_instance (μ : Measure H) (ν : Measure R)
    [IsProbabilityMeasure μ] [SigmaFinite ν] (f : H × R → ℝ≥0∞) (hF : Measurable f)
    {q : ℝ≥0∞} (hq : ∀ᵐ h ∂μ, (∫⁻ z, f (h,z) ∂ν)≤q) :
    (∫⁻ z, f z ∂(μ.prod ν))≤q := by
  rw [lintegral_prod _ hF.aemeasurable]
  exact (lintegral_mono_ae hq).trans_eq (by simp)

end
end DiffusionLower.Revision20261203
