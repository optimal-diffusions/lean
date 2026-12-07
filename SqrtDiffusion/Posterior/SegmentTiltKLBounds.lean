import SqrtDiffusion.Posterior.SegmentTiltKL

/-! # Explicit quadratic KL/log-partition control along the actual segment -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem segmentTiltMeasure_zero (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) :
    segmentTiltMeasure μ 0 Δ U = μ := by
  simp [segmentTiltMeasure, positiveWeightMeasure, segmentTiltDensity, segmentTiltPartition,
    segmentTiltWeight]

theorem segmentTiltMean_zero (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι)
    (hcenter : ∫ x, U x ∂μ = 0) : segmentTiltMean μ 0 Δ U = 0 := by
  rw [segmentTiltMean, segmentTiltMeasure_zero, hcenter]

/-- Numerical tail conditions are explicit and independent of the dimension/law. -/
theorem segmentTilt_tail_le_one_of_parameters (c K R : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ ^ 2 / c ≤ 1)
    (hR : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2) :
    (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1 := by
  have hpos : 0 < 4 / c := by positivity
  calc
    _ ≤ (4 / c) * Real.exp (-Real.log (4 / c)) :=
      mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith)) hpos.le
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne']

/-- The actual Jeffreys sum has quadratic displacement control throughout the segment. -/
theorem toReal_klDiv_sum_segmentTiltMeasure_le (θ c K R L : ℝ) (hc : 0 < c)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R) (hL : 1 ≤ L)
    (Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ)
    (hK : ∫ x, Real.exp (c * ‖U x‖ ^ 2) ∂μ ≤ Real.exp K)
    (hcenter : ∫ x, U x ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    (klDiv μ (segmentTiltMeasure μ θ Δ U) + klDiv (segmentTiltMeasure μ θ Δ U) μ).toReal ≤
      3 * L * θ ^ 2 * ‖Δ‖ ^ 2 := by
  have hm := norm_segmentTiltMean_sub_le 0 θ c K R L hc (by constructor <;> norm_num) hθ
    hR hL Δ hΔ htail U hU hexp hK hcenter hcov
  rw [segmentTiltMean_zero Δ U hcenter, sub_zero, sub_zero, abs_of_nonneg hθ.1] at hm
  rw [toReal_klDiv_sum_segmentTiltMeasure θ c hc Δ U hU hexp hcenter]
  calc
    _ ≤ θ * |⟪Δ, segmentTiltMean μ θ Δ U⟫| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hθ.1
    _ ≤ θ * (‖Δ‖ * ‖segmentTiltMean μ θ Δ U‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hθ.1
    _ ≤ θ * (‖Δ‖ * (3 * L * θ * ‖Δ‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) hθ.1
    _ = _ := by ring

/-- The actual log partition is bounded by the finite Jeffreys sum. -/
theorem log_segmentTiltPartition_le (θ c K R L : ℝ) (hc : 0 < c)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R) (hL : 1 ≤ L)
    (Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ)
    (hK : ∫ x, Real.exp (c * ‖U x‖ ^ 2) ∂μ ≤ Real.exp K)
    (hcenter : ∫ x, U x ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    Real.log (segmentTiltPartition μ θ Δ U) ≤ 3 * L * θ ^ 2 * ‖Δ‖ ^ 2 := by
  have hsum := toReal_klDiv_sum_segmentTiltMeasure_le θ c K R L hc hθ hR hL Δ hΔ htail U hU hexp hK hcenter hcov
  rw [ENNReal.toReal_add (klDiv_base_segmentTiltMeasure_ne_top θ c hc Δ U hU hexp)
    (klDiv_segmentTiltMeasure_base_ne_top θ c hc Δ U hU hexp hcenter),
    toReal_klDiv_base_segmentTiltMeasure θ c hc Δ U hU hexp hcenter] at hsum
  exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hsum

/-- Both KL directions are finite, and their actual extended-real sum has the same bound. -/
theorem klDiv_sum_segmentTiltMeasure_le (θ c K R L : ℝ) (hc : 0 < c)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R) (hL : 1 ≤ L)
    (Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun x => Real.exp (c * ‖U x‖ ^ 2)) μ)
    (hK : ∫ x, Real.exp (c * ‖U x‖ ^ 2) ∂μ ≤ Real.exp K)
    (hcenter : ∫ x, U x ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    klDiv μ (segmentTiltMeasure μ θ Δ U) + klDiv (segmentTiltMeasure μ θ Δ U) μ ≤
      ENNReal.ofReal (3 * L * θ ^ 2 * ‖Δ‖ ^ 2) := by
  have hfin : klDiv μ (segmentTiltMeasure μ θ Δ U) + klDiv (segmentTiltMeasure μ θ Δ U) μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨klDiv_base_segmentTiltMeasure_ne_top θ c hc Δ U hU hexp,
      klDiv_segmentTiltMeasure_base_ne_top θ c hc Δ U hU hexp hcenter⟩
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (toReal_klDiv_sum_segmentTiltMeasure_le θ c K R L hc hθ hR hL
    Δ hΔ htail U hU hexp hK hcenter hcov)

end SqrtDiffusion.Posterior
