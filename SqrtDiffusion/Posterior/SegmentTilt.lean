import SqrtDiffusion.Posterior.GaussianWeightedSecondMoment
import SqrtDiffusion.Posterior.GaussianTiltQuotient

/-! # Actual real exponential tilts along a segment -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The real spatial tilt, with segment parameter kept explicit. -/
def segmentTiltWeight (θ : ℝ) (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι)
    (ω : Ω) : ℝ := Real.exp (θ * ⟪Δ, U ω⟫)

def segmentTiltPartition (μ : Measure Ω) (θ : ℝ) (Δ : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) : ℝ := ∫ ω, segmentTiltWeight θ Δ U ω ∂μ

def segmentTiltDensity (μ : Measure Ω) (θ : ℝ) (Δ : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (ω : Ω) : ℝ :=
  (segmentTiltPartition μ θ Δ U)⁻¹ * segmentTiltWeight θ Δ U ω

def segmentTiltMeasure (μ : Measure Ω) (θ : ℝ) (Δ : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) : Measure Ω :=
  positiveWeightMeasure μ (segmentTiltDensity μ θ Δ U)

/-- Completion of the square leaves a quarter of the exponential moment for polynomial factors. -/
theorem segmentTilt_exponent_le (θ c : ℝ) (hc : 0 < c) (Δ u : EuclideanSpace ℝ ι) :
    θ * ⟪Δ, u⟫ ≤ c / 4 * ‖u‖ ^ 2 + θ ^ 2 * ‖Δ‖ ^ 2 / c := by
  have hinner : θ * ⟪Δ, u⟫ ≤ |θ| * ‖Δ‖ * ‖u‖ := by
    calc
      _ ≤ |θ * ⟪Δ, u⟫| := le_abs_self _
      _ = |θ| * |⟪Δ, u⟫| := abs_mul _ _
      _ ≤ |θ| * (‖Δ‖ * ‖u‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = _ := by ring
  have hs := sq_nonneg (c * ‖u‖ / 2 - |θ| * ‖Δ‖)
  have hdiv : c * (θ ^ 2 * ‖Δ‖ ^ 2 / c) = θ ^ 2 * ‖Δ‖ ^ 2 := by field_simp
  have habs : |θ| ^ 2 = θ ^ 2 := sq_abs θ
  have hy : |θ| * ‖Δ‖ * ‖u‖ ≤ c / 4 * ‖u‖ ^ 2 + θ ^ 2 * ‖Δ‖ ^ 2 / c := by
    apply (mul_le_mul_iff_left₀ hc).mp
    nlinarith
  exact hinner.trans hy

/-- Actual exponential integrability supplies every weighted radial polynomial moment. -/
theorem integrable_segmentTilt_norm_sq_rpow (θ c p : ℝ) (hc : 0 < c) (hp : 0 ≤ p)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ) :
    Integrable (fun ω => segmentTiltWeight θ Δ U ω * (‖U ω‖ ^ 2) ^ p) μ := by
  have hhalf : Integrable (fun ω => Real.exp ((c / 4 + c / 4) * ‖U ω‖ ^ 2)) μ := by
    refine hexp.mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hi := (integrable_rpow_mul_exp_of_exponential (Θ := fun ω => ‖U ω‖ ^ 2)
    (by fun_prop) (fun _ => sq_nonneg _) hp (show 0 < c / 4 by positivity) hhalf).const_mul
    (Real.exp (θ ^ 2 * ‖Δ‖ ^ 2 / c))
  refine hi.mono' (by unfold segmentTiltWeight; fun_prop) ?_
  filter_upwards [] with ω
  unfold segmentTiltWeight
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _))]
  have hb := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (segmentTilt_exponent_le θ c hc Δ (U ω)))
    (Real.rpow_nonneg (sq_nonneg ‖U ω‖) p)
  refine hb.trans_eq ?_
  rw [Real.exp_add]
  ring

theorem integrable_segmentTiltWeight (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ) :
    Integrable (segmentTiltWeight θ Δ U) μ := by
  simpa only [Real.rpow_zero, mul_one] using
    integrable_segmentTilt_norm_sq_rpow θ c 0 hc (by positivity) Δ U hU hexp

theorem integrable_segmentTilt_norm_sq (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ) :
    Integrable (fun ω => segmentTiltWeight θ Δ U ω * ‖U ω‖ ^ 2) μ := by
  simpa only [Real.rpow_one] using
    integrable_segmentTilt_norm_sq_rpow θ c 1 hc (by positivity) Δ U hU hexp

theorem integrable_segmentTilt_signal (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ) :
    Integrable (fun ω => segmentTiltWeight θ Δ U ω • U ω) μ := by
  have hi := (integrable_segmentTiltWeight θ c hc Δ U hU hexp).add
    (integrable_segmentTilt_norm_sq θ c hc Δ U hU hexp)
  refine hi.mono' (by unfold segmentTiltWeight; fun_prop) ?_
  filter_upwards [] with ω
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ segmentTiltWeight θ Δ U ω from Real.exp_nonneg _)]
  change segmentTiltWeight θ Δ U ω * ‖U ω‖ ≤ segmentTiltWeight θ Δ U ω + segmentTiltWeight θ Δ U ω * ‖U ω‖ ^ 2
  have hn : ‖U ω‖ ≤ 1 + ‖U ω‖ ^ 2 := by nlinarith [sq_nonneg (‖U ω‖ - 1 / 2)]
  nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ segmentTiltWeight θ Δ U ω from Real.exp_nonneg _)]

variable [IsProbabilityMeasure μ]

theorem segmentTiltPartition_ge_one (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) : 1 ≤ segmentTiltPartition μ θ Δ U := by
  have hiU : Integrable U μ := by
    simpa only [segmentTiltWeight, zero_mul, Real.exp_zero, one_smul] using
      integrable_segmentTilt_signal 0 c hc Δ U hU hexp
  have hiφ : Integrable (fun ω => θ * ⟪Δ, U ω⟫) μ :=
    ((innerSL ℝ Δ).integrable_comp hiU).const_mul θ
  have hφ : ∫ ω, θ * ⟪Δ, U ω⟫ ∂μ = 0 := by
    rw [integral_const_mul, integral_inner hiU Δ, hcenter, inner_zero_right, mul_zero]
  have h := exp_integral_le_integral_exp_real _ hiφ
    (integrable_segmentTiltWeight θ c hc Δ U hU hexp)
  simpa only [hφ, Real.exp_zero, segmentTiltPartition, segmentTiltWeight] using h

theorem isProbabilityMeasure_segmentTiltMeasure (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) : IsProbabilityMeasure (segmentTiltMeasure μ θ Δ U) := by
  have hZ := segmentTiltPartition_ge_one θ c hc Δ U hU hexp hcenter
  have hZne : segmentTiltPartition μ θ Δ U ≠ 0 := by linarith
  apply isProbabilityMeasure_positiveWeightMeasure
  · exact (integrable_segmentTiltWeight θ c hc Δ U hU hexp).const_mul _
  · exact Filter.Eventually.of_forall fun _ => mul_nonneg (inv_nonneg.2 (by linarith)) (Real.exp_nonneg _)
  · change ∫ ω, (segmentTiltPartition μ θ Δ U)⁻¹ * segmentTiltWeight θ Δ U ω ∂μ = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZne

/-- The normalized density is pointwise dominated by the unnormalized positive weight. -/
theorem segmentTiltDensity_nonneg_le (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) (ω : Ω) :
    0 ≤ segmentTiltDensity μ θ Δ U ω ∧ segmentTiltDensity μ θ Δ U ω ≤ segmentTiltWeight θ Δ U ω := by
  have hZ := segmentTiltPartition_ge_one θ c hc Δ U hU hexp hcenter
  have hpos : 0 < segmentTiltPartition μ θ Δ U := by linarith
  have hi : (segmentTiltPartition μ θ Δ U)⁻¹ ≤ 1 := (inv_le_one₀ hpos).2 hZ
  exact ⟨mul_nonneg (inv_nonneg.2 hpos.le) (Real.exp_nonneg _),
    (mul_le_mul_of_nonneg_right hi (Real.exp_nonneg _)).trans_eq (one_mul _)⟩

theorem integrable_segmentTiltMeasure_norm_sq (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    Integrable (fun ω => ‖U ω‖ ^ 2) (segmentTiltMeasure μ θ Δ U) := by
  apply integrable_positiveWeightMeasure_of_weighted
  · unfold segmentTiltDensity segmentTiltWeight; fun_prop
  · exact Filter.Eventually.of_forall fun ω => (segmentTiltDensity_nonneg_le θ c hc Δ U hU hexp hcenter ω).1
  · simpa only [smul_eq_mul, segmentTiltDensity, mul_assoc] using
      (integrable_segmentTilt_norm_sq θ c hc Δ U hU hexp).const_mul ((segmentTiltPartition μ θ Δ U)⁻¹)

theorem integrable_segmentTiltMeasure_signal (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) : Integrable U (segmentTiltMeasure μ θ Δ U) := by
  apply integrable_positiveWeightMeasure_of_weighted
  · unfold segmentTiltDensity segmentTiltWeight; fun_prop
  · exact Filter.Eventually.of_forall fun ω => (segmentTiltDensity_nonneg_le θ c hc Δ U hU hexp hcenter ω).1
  · have hi := (integrable_segmentTilt_signal θ c hc Δ U hU hexp).smul ((segmentTiltPartition μ θ Δ U)⁻¹)
    apply hi.congr
    filter_upwards [] with ω
    change (segmentTiltPartition μ θ Δ U)⁻¹ • (segmentTiltWeight θ Δ U ω • U ω) =
      ((segmentTiltPartition μ θ Δ U)⁻¹ * segmentTiltWeight θ Δ U ω) • U ω
    exact (mul_smul (segmentTiltPartition μ θ Δ U)⁻¹ (segmentTiltWeight θ Δ U ω) (U ω)).symm

/-- The segment mean is the actual Bochner mean of the normalized probability law. -/
def segmentTiltMean (μ : Measure Ω) (θ : ℝ) (Δ : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := ∫ ω, U ω ∂segmentTiltMeasure μ θ Δ U

theorem segmentTiltMean_eq_quotient (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    segmentTiltMean μ θ Δ U = (segmentTiltPartition μ θ Δ U)⁻¹ •
      ∫ ω, segmentTiltWeight θ Δ U ω • U ω ∂μ := by
  rw [segmentTiltMean, segmentTiltMeasure, integral_positiveWeightMeasure_eq_weighted]
  · simp only [segmentTiltDensity, mul_smul, integral_smul]
  · unfold segmentTiltDensity segmentTiltWeight; fun_prop
  · exact Filter.Eventually.of_forall fun ω => (segmentTiltDensity_nonneg_le θ c hc Δ U hU hexp hcenter ω).1

end SqrtDiffusion.Posterior
