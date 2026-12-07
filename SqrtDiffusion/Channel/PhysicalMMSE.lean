import SqrtDiffusion.Channel.DataCovariance
import SqrtDiffusion.Channel.ObservationTransport
import SqrtDiffusion.Channel.TraceEnergyDerivative
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def dataNoiseCovariance (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : E →L[ℝ] E :=
  dataPosteriorCovariance μ u (Real.exp u • z)
lemma dataNoiseCovariance_eq (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) :
    dataNoiseCovariance μ u z = InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin (dataNoisePosterior μ u z)) := rfl
lemma measurable_dataNoiseCovariance (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Measurable (dataNoiseCovariance μ u) := by
  unfold dataNoiseCovariance
  simp_rw [dataPosteriorCovariance_eq_rescaled]
  have hm := (measurable_posteriorCovariance μ).comp (show Measurable (fun z : E => (u,Real.exp u • z)) from by fun_prop)
  convert (measurable_const (a := (Real.exp (-u))^2)).smul hm using 1
  rfl
noncomputable def dataNoiseMMSE (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : ℝ :=
  ∫ z, operatorTrace (dataNoiseCovariance μ u z) ∂dataNoiseOutputLaw μ u
lemma dataNoiseMMSE_eq_rescaled (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    dataNoiseMMSE μ u = (Real.exp (-u))^2 *
      (∫ z, operatorTrace (posteriorCovariance μ u z) ∂outputLaw μ u) := by
  unfold dataNoiseMMSE
  rw [dataNoiseOutputLaw_eq_map, integral_map (f := fun z => operatorTrace (dataNoiseCovariance μ u z)) (noiseScaleEquiv u).measurable.aemeasurable
    ((operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ).continuous.measurable.comp (measurable_dataNoiseCovariance μ u)).aestronglyMeasurable]
  simp only [dataNoiseCovariance, noiseScaleEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  simp_rw [trace_dataPosteriorCovariance_eq_rescaled]
  rw [integral_const_mul]
lemma hasDerivAt_dataNoiseMMSE (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    HasDerivAt (dataNoiseMMSE μ)
      (-2 * (Real.exp (-u))^2 * (∫ z, covarianceEnergy μ u z ∂outputLaw μ u)) u := by
  have he := (((hasDerivAt_id u).neg).exp).pow 2
  have h := he.mul (hasDerivAt_integral_trace_posteriorCovariance μ hμ u)
  convert h using 1
  · funext t
    exact dataNoiseMMSE_eq_rescaled μ t
  · simp only [Pi.pow_apply, Pi.neg_apply, id_eq]
    ring
noncomputable def varianceToLogSNR (t : ℝ) : ℝ := -Real.log t / 2
lemma exp_neg_varianceToLogSNR_sq {t : ℝ} (ht : 0 < t) :
    (Real.exp (-varianceToLogSNR t))^2 = t := by
  rw [← Real.exp_nat_mul]
  have he : (2:ℝ) * (-varianceToLogSNR t) = Real.log t := by unfold varianceToLogSNR; ring
  norm_num only at ⊢
  rw [he, Real.exp_log ht]
lemma exp_neg_varianceToLogSNR {t : ℝ} (ht : 0 < t) :
    Real.exp (-varianceToLogSNR t) = Real.sqrt t := by
  have h := exp_neg_varianceToLogSNR_sq ht
  nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t, Real.exp_pos (-varianceToLogSNR t)]
noncomputable def physicalMMSE (μ : Measure E) [IsFiniteMeasure μ] (t : ℝ) : ℝ :=
  dataNoiseMMSE μ (varianceToLogSNR t)
lemma physicalMMSE_eq_rescaled (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) : physicalMMSE μ t = t *
      (∫ z, operatorTrace (posteriorCovariance μ (varianceToLogSNR t) z) ∂outputLaw μ (varianceToLogSNR t)) := by
  rw [physicalMMSE, dataNoiseMMSE_eq_rescaled, exp_neg_varianceToLogSNR_sq ht]
lemma hasDerivAt_physicalMMSE (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (physicalMMSE μ)
      (∫ z, covarianceEnergy μ (varianceToLogSNR t) z ∂outputLaw μ (varianceToLogSNR t)) t := by
  have hu : HasDerivAt varianceToLogSNR (-t⁻¹/2) t := ((Real.hasDerivAt_log ht.ne').neg).div_const 2
  have h := (hasDerivAt_dataNoiseMMSE μ hμ (varianceToLogSNR t)).comp t hu
  convert h using 1
  · rfl
  · rw [exp_neg_varianceToLogSNR_sq ht]
    field_simp
lemma physical_outputLaw_eq (μ : Measure E) {t : ℝ} (ht : 0 < t) :
    dataNoiseOutputLaw μ (varianceToLogSNR t) =
      (μ.prod (stdGaussian E)).map (fun p => p.1+Real.sqrt t • p.2) := by
  unfold dataNoiseOutputLaw
  rw [exp_neg_varianceToLogSNR ht]
lemma physical_jointLaw_eq (μ : Measure E) {t : ℝ} (ht : 0 < t) :
    dataNoiseJointLaw μ (varianceToLogSNR t) =
      (μ.prod (stdGaussian E)).map (fun p => (p.1+Real.sqrt t • p.2,p.1)) := by
  unfold dataNoiseJointLaw
  rw [exp_neg_varianceToLogSNR ht]
lemma physical_posterior_disintegration (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    ((μ.prod (stdGaussian E)).map (fun p => p.1+Real.sqrt t • p.2)) ⊗ₘ
      dataNoisePosterior μ (varianceToLogSNR t) =
      (μ.prod (stdGaussian E)).map (fun p => (p.1+Real.sqrt t • p.2,p.1)) := by
  rw [← physical_outputLaw_eq μ ht, ← physical_jointLaw_eq μ ht]
  exact dataNoise_disintegration μ (varianceToLogSNR t)
lemma physicalMMSE_eq_conditional_covariance (μ : Measure E) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    physicalMMSE μ t = ∫ z,
      operatorTrace (InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin
        (dataNoisePosterior μ (varianceToLogSNR t) z)))
      ∂(μ.prod (stdGaussian E)).map (fun p => p.1+Real.sqrt t • p.2) := by
  rw [← physical_outputLaw_eq μ ht]
  rfl
noncomputable def dataNoiseCovarianceEnergy (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : ℝ :=
  operatorTrace ((dataNoiseCovariance μ u z).comp (dataNoiseCovariance μ u z))
lemma dataNoiseCovarianceEnergy_eq_rescaled (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : dataNoiseCovarianceEnergy μ u z =
      (Real.exp (-u))^4 * covarianceEnergy μ u (Real.exp u • z) := by
  unfold dataNoiseCovarianceEnergy dataNoiseCovariance
  rw [dataPosteriorCovariance_eq_rescaled]
  have he (a : ℝ) (C : E →L[ℝ] E) : (a • C).comp (a • C) = a^2 • C.comp C := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul, pow_two]
  rw [he, map_smul]
  simp only [smul_eq_mul, ← pow_mul, covarianceEnergy]
lemma measurable_dataNoiseCovarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Measurable (dataNoiseCovarianceEnergy μ u) := by
  change Measurable (fun z => dataNoiseCovarianceEnergy μ u z)
  simp_rw [dataNoiseCovarianceEnergy_eq_rescaled]
  exact measurable_const.mul ((measurable_covarianceEnergy μ u).comp (show Measurable (fun z : E => Real.exp u • z) from by fun_prop))
lemma integral_dataNoiseCovarianceEnergy_eq_rescaled (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : (∫ z, dataNoiseCovarianceEnergy μ u z ∂dataNoiseOutputLaw μ u) =
      (Real.exp (-u))^4 * (∫ z, covarianceEnergy μ u z ∂outputLaw μ u) := by
  rw [dataNoiseOutputLaw_eq_map, integral_map (f := dataNoiseCovarianceEnergy μ u)
    (noiseScaleEquiv u).measurable.aemeasurable (measurable_dataNoiseCovarianceEnergy μ u).aestronglyMeasurable]
  simp_rw [dataNoiseCovarianceEnergy_eq_rescaled]
  simp only [noiseScaleEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [integral_const_mul]
lemma hasDerivAt_physicalMMSE_covariance (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (physicalMMSE μ)
      (t⁻¹^2 * ∫ z, dataNoiseCovarianceEnergy μ (varianceToLogSNR t) z
        ∂(μ.prod (stdGaussian E)).map (fun p => p.1+Real.sqrt t • p.2)) t := by
  have h := hasDerivAt_physicalMMSE μ hμ ht
  rw [← physical_outputLaw_eq μ ht, integral_dataNoiseCovarianceEnergy_eq_rescaled]
  have hs : (Real.exp (-varianceToLogSNR t))^4 = t^2 := by
    rw [show (4:ℕ)=2*2 by norm_num, pow_mul, exp_neg_varianceToLogSNR_sq ht]
  rw [hs]
  convert h using 1
  field_simp
lemma integrable_trace_dataNoiseCovariance (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (fun z => operatorTrace (dataNoiseCovariance μ u z)) (dataNoiseOutputLaw μ u) := by
  rw [dataNoiseOutputLaw_eq_map]
  apply (integrable_map_measure
    ((operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ).continuous.measurable.comp
      (measurable_dataNoiseCovariance μ u)).aestronglyMeasurable
    (noiseScaleEquiv u).measurable.aemeasurable).mpr
  simp only [Function.comp_def, dataNoiseCovariance, noiseScaleEquiv,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, smul_smul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_smul]
  simp_rw [trace_dataPosteriorCovariance_eq_rescaled]
  exact (integrable_trace_posteriorCovariance μ u).const_mul _
lemma integrable_dataNoiseCovarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (dataNoiseCovarianceEnergy μ u) (dataNoiseOutputLaw μ u) := by
  rw [dataNoiseOutputLaw_eq_map]
  apply (integrable_map_measure (measurable_dataNoiseCovarianceEnergy μ u).aestronglyMeasurable
    (noiseScaleEquiv u).measurable.aemeasurable).mpr
  simp only [Function.comp_def]
  simp_rw [dataNoiseCovarianceEnergy_eq_rescaled]
  simp only [noiseScaleEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, smul_smul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  exact (integrable_covarianceEnergy μ u).const_mul _
end SqrtDiffusion.Channel
