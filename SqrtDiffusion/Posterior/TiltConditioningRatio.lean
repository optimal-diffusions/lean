import SqrtDiffusion.Posterior.TiltConditioningGaussianMoments

/-! # Exact full and restricted negative-quadratic likelihood ratios -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Completing the Gaussian square proves all fixed-observation scalar sections finite. -/
theorem integrable_tiltConditioningLikelihoodWeight_section (t : ℝ) (β g : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) :
    Integrable (fun ω => tiltConditioningLikelihoodWeight t β g (U ω)) μ := by
  simp_rw [tiltConditioningLikelihoodWeight_eq_gaussianExponential]
  exact integrable_unbounded_gaussianExponential_section t (t • β + g) U hU

omit [IsProbabilityMeasure μ] in
/-- Actual signal integrability supplies all vector sections, independently of Gaussian tail estimates. -/
theorem integrable_tiltConditioningLikelihood_signal_section (t : ℝ) (β g : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hiU : Integrable U μ) :
    Integrable (fun ω => tiltConditioningLikelihoodWeight t β g (U ω) • U ω) μ := by
  refine (hiU.norm.const_mul (Real.exp (‖t • β + g‖ ^ 2 / 2))).mono' (by unfold tiltConditioningLikelihoodWeight gaussianExponential; fun_prop) ?_
  filter_upwards [] with ω
  rw [norm_smul, Real.norm_eq_abs, tiltConditioningLikelihoodWeight_eq_gaussianExponential]
  exact mul_le_mul_of_nonneg_right (norm_gaussianExponential_le_exp_norm_sq t (t • β + g) (U ω)) (norm_nonneg _)

/-- The full anchored denominator has the same moment-based Jensen floor as the zero-anchor likelihood. -/
theorem gaussianTiltPartition_unbounded_anchor_lower (t : ℝ) (β g : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hiU : Integrable U μ)
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) (hcenter : ∫ ω, U ω ∂μ = 0) :
    Real.exp (-t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) ≤ gaussianTiltPartition μ (t ^ 2) t β U g := by
  have heq : gaussianTiltPartition μ (t ^ 2) t β U g = gaussianTiltPartition μ 0 t 0 U (t • β + g) := by
    unfold gaussianTiltPartition gaussianWeightedNumerator
    simp only [zero_mul, Real.exp_zero, one_mul]
    apply integral_congr_ae
    filter_upwards [] with ω
    exact tiltConditioningLikelihoodWeight_eq_gaussianExponential t β g (U ω)
  rw [heq]
  exact gaussianTiltPartition_unbounded_lower t U hU hiU hi2 hcenter (t • β + g)

/-- Conditioning normalization cancels from the actual restricted ratio. -/
theorem gaussianTiltMean_tiltConditioning_eq_restricted_ratio (t : ℝ) (β g r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hA : μ (tiltConditioningSet r U R) ≠ 0) :
    gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g =
      (∫ ω in tiltConditioningSet r U R, tiltConditioningLikelihoodWeight t β g (U ω) ∂μ)⁻¹ •
        ∫ ω in tiltConditioningSet r U R, tiltConditioningLikelihoodWeight t β g (U ω) • U ω ∂μ := by
  let α := μ.real (tiltConditioningSet r U R)
  let ZA := ∫ ω in tiltConditioningSet r U R, tiltConditioningLikelihoodWeight t β g (U ω) ∂μ
  let NA := ∫ ω in tiltConditioningSet r U R, tiltConditioningLikelihoodWeight t β g (U ω) • U ω ∂μ
  have hα : 0 < α := ENNReal.toReal_pos hA (measure_ne_top μ _)
  have hZ : gaussianTiltPartition (tiltConditioningLaw μ r U R) (t ^ 2) t β U g = α⁻¹ * ZA :=
    integral_tiltConditioningLaw _ r U R
  have hZpos : 0 < α⁻¹ * ZA := by
    rw [← hZ]
    exact gaussianTiltPartition_tiltConditioning_pos t β g r U hU R hR hA
  have hZA : ZA ≠ 0 := by intro hz; simp only [hz, mul_zero] at hZpos; linarith
  unfold gaussianTiltMean
  rw [hZ, integral_tiltConditioningLaw]
  change (α⁻¹ * ZA)⁻¹ • α⁻¹ • NA = ZA⁻¹ • NA
  rw [smul_smul]
  congr 1
  field_simp

/-- The exact full-minus-restricted ratio includes the denominator tail correction. -/
theorem gaussianTiltMean_sub_tiltConditioning_eq (t : ℝ) (β g r : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hiU : Integrable U μ)
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) (hcenter : ∫ ω, U ω ∂μ = 0)
    (R : ℝ) (hR : 0 ≤ R) (hA : μ (tiltConditioningSet r U R) ≠ 0) :
    gaussianTiltMean μ (t ^ 2) t β U g - gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g =
      (gaussianTiltPartition μ (t ^ 2) t β U g)⁻¹ •
        ((∫ ω in (tiltConditioningSet r U R)ᶜ, tiltConditioningLikelihoodWeight t β g (U ω) • U ω ∂μ) -
          (∫ ω in (tiltConditioningSet r U R)ᶜ, tiltConditioningLikelihoodWeight t β g (U ω) ∂μ) •
            gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g) := by
  let A := tiltConditioningSet r U R
  let W := fun ω => tiltConditioningLikelihoodWeight t β g (U ω)
  let Z := gaussianTiltPartition μ (t ^ 2) t β U g
  let M := gaussianTiltMean (tiltConditioningLaw μ r U R) (t ^ 2) t β U g
  let ZA := ∫ ω in A, W ω ∂μ
  let ZT := ∫ ω in Aᶜ, W ω ∂μ
  let NA := ∫ ω in A, W ω • U ω ∂μ
  let NT := ∫ ω in Aᶜ, W ω • U ω ∂μ
  have hZ : 0 < Z := (Real.exp_pos _).trans_le (gaussianTiltPartition_unbounded_anchor_lower t β g U hU hiU hi2 hcenter)
  have hα : 0 < μ.real A := ENNReal.toReal_pos hA (measure_ne_top μ _)
  have hZcond : 0 < (μ.real A)⁻¹ * ZA := by
    have h := gaussianTiltPartition_tiltConditioning_pos t β g r U hU R hR hA
    rwa [show gaussianTiltPartition (tiltConditioningLaw μ r U R) (t ^ 2) t β U g =
      (μ.real A)⁻¹ * ZA from integral_tiltConditioningLaw _ r U R] at h
  have hZA : ZA ≠ 0 := by intro hz; simp only [hz, mul_zero] at hZcond; linarith
  have hM : M = ZA⁻¹ • NA := gaussianTiltMean_tiltConditioning_eq_restricted_ratio t β g r U hU R hR hA
  have hZsplit : Z = ZA + ZT := (integral_add_compl (measurableSet_tiltConditioningSet r U hU R)
    (integrable_tiltConditioningLikelihoodWeight_section t β g U hU)).symm
  have hNsplit : (∫ ω, W ω • U ω ∂μ) = NA + NT :=
    (integral_add_compl (measurableSet_tiltConditioningSet r U hU R)
      (integrable_tiltConditioningLikelihood_signal_section t β g U hU hiU)).symm
  change Z⁻¹ • (∫ ω, W ω • U ω ∂μ) - M = Z⁻¹ • (NT - ZT • M)
  rw [hNsplit, hM]
  have hcoeff : Z⁻¹ - ZA⁻¹ = -(Z⁻¹ * ZT * ZA⁻¹) := by
    field_simp
    linarith [hZsplit]
  rw [smul_add, smul_sub, smul_smul]
  calc
    _ = (Z⁻¹ - ZA⁻¹) • NA + Z⁻¹ • NT := by module
    _ = -(Z⁻¹ * ZT * ZA⁻¹) • NA + Z⁻¹ • NT := by rw [hcoeff]
    _ = _ := by module

end SqrtDiffusion.Posterior
