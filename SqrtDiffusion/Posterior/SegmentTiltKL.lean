import SqrtDiffusion.Posterior.SegmentTiltDerivative
import SqrtDiffusion.Posterior.ChannelPosteriorKL

/-! # Finite KL and exact Jeffreys identities for the actual exponential segment -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The existing positive-density segment law is exactly the standard exponential tilt. -/
theorem segmentTiltMeasure_eq_tilted (θ : ℝ) (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) :
    segmentTiltMeasure μ θ Δ U = μ.tilted (fun x => θ * ⟪Δ, U x⟫) := by
  unfold segmentTiltMeasure positiveWeightMeasure Measure.tilted
  congr 1
  funext x
  congr 1
  unfold segmentTiltDensity segmentTiltPartition segmentTiltWeight
  rw [div_eq_inv_mul]

theorem segmentTiltMeasure_absolutelyContinuous (θ : ℝ)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) : segmentTiltMeasure μ θ Δ U ≪ μ := by
  rw [segmentTiltMeasure_eq_tilted]
  exact tilted_absolutelyContinuous _ _

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem absolutelyContinuous_segmentTiltMeasure (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ) :
    μ ≪ segmentTiltMeasure μ θ Δ U := by
  rw [segmentTiltMeasure_eq_tilted]
  exact absolutelyContinuous_tilted (integrable_segmentTiltWeight θ c hc Δ U hU hexp)

theorem llr_base_segmentTiltMeasure (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ) :
    llr μ (segmentTiltMeasure μ θ Δ U) =ᵐ[μ] fun x =>
      -θ * ⟪Δ, U x⟫ + Real.log (segmentTiltPartition μ θ Δ U) := by
  rw [segmentTiltMeasure_eq_tilted]
  have h := llr_tilted_right (μ := μ) (ν := μ) (f := fun x => θ * ⟪Δ, U x⟫)
    (Measure.AbsolutelyContinuous.refl _) (integrable_segmentTiltWeight θ c hc Δ U hU hexp)
  filter_upwards [h, llr_self μ] with x hx hself
  simp only [hx, hself, Pi.zero_apply, add_zero, segmentTiltPartition, segmentTiltWeight]
  ring

theorem llr_segmentTiltMeasure_base (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ)
    (hcenter : ∫ x, U x ∂μ = 0) :
    llr (segmentTiltMeasure μ θ Δ U) μ =ᵐ[segmentTiltMeasure μ θ Δ U] fun x =>
      θ * ⟪Δ, U x⟫ - Real.log (segmentTiltPartition μ θ Δ U) := by
  have : IsProbabilityMeasure (segmentTiltMeasure μ θ Δ U) :=
    isProbabilityMeasure_segmentTiltMeasure θ c hc Δ U hU hexp hcenter
  have h := llr_tilted_left (μ := μ) (ν := μ) (f := fun x => θ * ⟪Δ, U x⟫)
    (Measure.AbsolutelyContinuous.refl _) (integrable_segmentTiltWeight θ c hc Δ U hU hexp)
    (by fun_prop)
  rw [← segmentTiltMeasure_eq_tilted] at h
  have hνμ := segmentTiltMeasure_absolutelyContinuous (μ := μ) θ Δ U
  filter_upwards [hνμ.ae_le h, hνμ.ae_le (llr_self μ)] with x hx hself
  simpa only [hself, Pi.zero_apply, add_zero, segmentTiltPartition, segmentTiltWeight] using hx

theorem integrable_llr_base_segmentTiltMeasure (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ) :
    Integrable (llr μ (segmentTiltMeasure μ θ Δ U)) μ := by
  have hiU : Integrable U μ := by
    simpa only [segmentTiltWeight, zero_mul, Real.exp_zero, one_smul] using
      integrable_segmentTilt_signal 0 c hc Δ U hU hexp
  exact (((hiU.const_inner Δ).const_mul (-θ)).add (integrable_const _)).congr
    (llr_base_segmentTiltMeasure θ c hc Δ U hU hexp).symm

theorem integrable_llr_segmentTiltMeasure_base (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ)
    (hcenter : ∫ x, U x ∂μ = 0) :
    Integrable (llr (segmentTiltMeasure μ θ Δ U) μ) (segmentTiltMeasure μ θ Δ U) := by
  have : IsProbabilityMeasure (segmentTiltMeasure μ θ Δ U) :=
    isProbabilityMeasure_segmentTiltMeasure θ c hc Δ U hU hexp hcenter
  have hiU := integrable_segmentTiltMeasure_signal θ c hc Δ U hU hexp hcenter
  exact (((hiU.const_inner Δ).const_mul θ).sub (integrable_const _)).congr
    (llr_segmentTiltMeasure_base θ c hc Δ U hU hexp hcenter).symm

theorem klDiv_base_segmentTiltMeasure_ne_top (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ) :
    klDiv μ (segmentTiltMeasure μ θ Δ U) ≠ ∞ :=
  klDiv_ne_top (absolutelyContinuous_segmentTiltMeasure θ c hc Δ U hU hexp)
    (integrable_llr_base_segmentTiltMeasure θ c hc Δ U hU hexp)

theorem klDiv_segmentTiltMeasure_base_ne_top (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ)
    (hcenter : ∫ x, U x ∂μ = 0) :
    klDiv (segmentTiltMeasure μ θ Δ U) μ ≠ ∞ := by
  have : IsProbabilityMeasure (segmentTiltMeasure μ θ Δ U) :=
    isProbabilityMeasure_segmentTiltMeasure θ c hc Δ U hU hexp hcenter
  exact klDiv_ne_top (segmentTiltMeasure_absolutelyContinuous θ Δ U)
    (integrable_llr_segmentTiltMeasure_base θ c hc Δ U hU hexp hcenter)

theorem toReal_klDiv_base_segmentTiltMeasure (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ)
    (hcenter : ∫ x, U x ∂μ = 0) :
    (klDiv μ (segmentTiltMeasure μ θ Δ U)).toReal = Real.log (segmentTiltPartition μ θ Δ U) := by
  have : IsProbabilityMeasure (segmentTiltMeasure μ θ Δ U) :=
    isProbabilityMeasure_segmentTiltMeasure θ c hc Δ U hU hexp hcenter
  have hiU : Integrable U μ := by
    simpa only [segmentTiltWeight, zero_mul, Real.exp_zero, one_smul] using
      integrable_segmentTilt_signal 0 c hc Δ U hU hexp
  rw [toReal_klDiv (absolutelyContinuous_segmentTiltMeasure θ c hc Δ U hU hexp)
    (integrable_llr_base_segmentTiltMeasure θ c hc Δ U hU hexp)]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae (llr_base_segmentTiltMeasure θ c hc Δ U hU hexp),
    integral_add ((hiU.const_inner Δ).const_mul (-θ)) (integrable_const _),
    integral_const_mul, integral_inner hiU Δ, hcenter, inner_zero_right]
  simp

theorem toReal_klDiv_segmentTiltMeasure_base (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ)
    (hcenter : ∫ x, U x ∂μ = 0) :
    (klDiv (segmentTiltMeasure μ θ Δ U) μ).toReal =
      θ * ⟪Δ, segmentTiltMean μ θ Δ U⟫ - Real.log (segmentTiltPartition μ θ Δ U) := by
  have : IsProbabilityMeasure (segmentTiltMeasure μ θ Δ U) :=
    isProbabilityMeasure_segmentTiltMeasure θ c hc Δ U hU hexp hcenter
  have hiU := integrable_segmentTiltMeasure_signal θ c hc Δ U hU hexp hcenter
  rw [toReal_klDiv (segmentTiltMeasure_absolutelyContinuous θ Δ U)
    (integrable_llr_segmentTiltMeasure_base θ c hc Δ U hU hexp hcenter)]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae (llr_segmentTiltMeasure_base θ c hc Δ U hU hexp hcenter),
    integral_sub ((hiU.const_inner Δ).const_mul θ) (integrable_const _), integral_const_mul,
    integral_inner hiU Δ]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, segmentTiltMean]

/-- Jeffreys uses the sum of the two actual KL divergences on the original carrier. -/
theorem toReal_klDiv_sum_segmentTiltMeasure (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ)
    (hcenter : ∫ x, U x ∂μ = 0) :
    (klDiv μ (segmentTiltMeasure μ θ Δ U) + klDiv (segmentTiltMeasure μ θ Δ U) μ).toReal =
      θ * ⟪Δ, segmentTiltMean μ θ Δ U⟫ := by
  rw [ENNReal.toReal_add (klDiv_base_segmentTiltMeasure_ne_top θ c hc Δ U hU hexp)
    (klDiv_segmentTiltMeasure_base_ne_top θ c hc Δ U hU hexp hcenter),
    toReal_klDiv_base_segmentTiltMeasure θ c hc Δ U hU hexp hcenter,
    toReal_klDiv_segmentTiltMeasure_base θ c hc Δ U hU hexp hcenter]
  ring

end SqrtDiffusion.Posterior
