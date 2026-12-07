import SqrtDiffusion.Posterior.TiltConditioningUnboundedTracePrecision

/-! # Actual Gaussian error bounds in the common scalar conditioning envelope -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

private theorem conditioning_actual_error_terms_le {c K R a p b : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 1 ≤ R) (hp : 2 ≤ p) (ha : 0 < a)
    (hb : 0 ≤ b) (hprec : a * p * R ^ 2 ≤ 1 / 32) :
    4 * conditioningTailFactor c K R / c +
      conditioningInversePartitionEnvelope c K a * (4 * p / c + R ^ 2) *
        conditioningGaussianTailEnvelope c K R a p b ≤ conditioningRawErrorSum c K R a p b ∧
    72 * a * p * R * conditioningCovarianceError c K R +
      2 * conditioningTailFactor c K R / Real.sqrt c +
      Real.sqrt a * Real.sqrt (p - 1) * conditioningCovarianceError c K R +
      conditioningInversePartitionEnvelope c K a * (Real.sqrt (2 * p / c) + R) *
        conditioningGaussianTailEnvelope c K R a p b ≤ conditioningRawErrorSum c K R a p b ∧
    conditioningCovarianceError c K R + conditioningInversePartitionEnvelope c K a *
      ((2 * p / Real.sqrt c) * conditioningGaussianTailEnvelope c K R a p b +
        (16 * R * Real.sqrt p) * conditioningGaussianTailEnvelope c K R a (2 * p) b) ≤
      conditioningRawErrorSum c K R a p b := by
  let E := conditioningTailFactor c K R
  let η := conditioningCovarianceError c K R
  let J := conditioningInversePartitionEnvelope c K a
  let B := conditioningGaussianTailEnvelope c K R a p b
  let B₂ := conditioningGaussianTailEnvelope c K R a (2 * p) b
  let V := Real.sqrt (2 * p / c) + R
  let Q := 4 * p / c + R ^ 2
  let P := 2 * p / Real.sqrt c + 16 * R * Real.sqrt p
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hη : 0 ≤ η := by dsimp [η, conditioningCovarianceError]; positivity
  have hJ : 0 ≤ J := Real.exp_nonneg _
  have hB : 0 ≤ B := Real.exp_nonneg _
  have hB₂ : 0 ≤ B₂ := Real.exp_nonneg _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hVB : 0 ≤ J * V * B := by positivity
  have hQB : 0 ≤ J * Q * B := by positivity
  have hPB : 0 ≤ J * P * B₂ := by positivity
  have hmean : 0 ≤ 2 * E / Real.sqrt c := by positivity
  have hres : 0 ≤ 4 * E / c := by positivity
  have hsplit : conditioningRawErrorSum c K R a p b =
      J * V * B + J * Q * B + J * P * B₂ + 5 * η + 2 * E / Real.sqrt c + 4 * E / c := by
    unfold conditioningRawErrorSum
    dsimp [E, η, J, B, B₂, V, Q, P]
    ring
  have hlin := conditioning_linear_extra_le hc hK hR hp ha hprec
  rw [Real.sqrt_mul ha.le] at hlin
  change 72 * a * p * R * η + 2 * E / Real.sqrt c + Real.sqrt a * Real.sqrt (p - 1) * η ≤
    4 * η + 2 * E / Real.sqrt c at hlin
  have hmono : B ≤ B₂ := conditioningGaussianTailEnvelope_mono_order hc (by linarith) hb
  have hprojection : J * ((2 * p / Real.sqrt c) * B + (16 * R * Real.sqrt p) * B₂) ≤ J * P * B₂ := by
    calc
      _ ≤ J * ((2 * p / Real.sqrt c) * B₂ + (16 * R * Real.sqrt p) * B₂) := by gcongr
      _ = _ := by dsimp [P]; ring
  constructor
  · change 4 * E / c + J * Q * B ≤ _
    rw [hsplit]
    linarith
  constructor
  · change 72 * a * p * R * η + 2 * E / Real.sqrt c + Real.sqrt a * Real.sqrt (p - 1) * η + J * V * B ≤ _
    rw [hsplit]
    linarith
  · apply (add_le_add le_rfl hprojection).trans
    rw [hsplit]
    linarith

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Full even residual with the genuinely derived common raw-error envelope. -/
theorem gaussianTiltMean_unbounded_even_projection_rawEnvelope
    (a p c K R L : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hR : 0 ≤ R) (hL1 : 1 ≤ L) (hLR : L ≤ R ^ 2)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hβ : ‖β‖ ^ 2 ≤ L)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : conditioningTailFactor c K R ≤ 1 / 2) (herror : conditioningCovarianceError c K R ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hsmall : a * p * R ^ 2 ≤ 1 / 32) (hgauss : a * p ^ 2 ≤ c / 8) :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (2304 * a * p * R ^ 2 * L + conditioningRawErrorSum c K R a p (‖β‖ ^ 2)) := by
  have h := gaussianTiltMean_unbounded_even_projection_precision a p c K R L ha hp hc hK1 hR hL1 hLR
    β r U hU hβ hexp hK hE herror hcenter hcov (by linarith) hgauss
  have hR1 : 1 ≤ R := by nlinarith
  have herr := (conditioning_actual_error_terms_le hc hK1 hR1 hp ha (sq_nonneg ‖β‖) hsmall).1
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  dsimp [conditioningTailFactor, conditioningInversePartitionEnvelope, conditioningGaussianTailEnvelope] at herr
  convert add_le_add (le_rfl : 2304 * a * p * R ^ 2 * L ≤ 2304 * a * p * R ^ 2 * L) herr using 1; ring

/-- Full-radius unbounded linearization, with no covariance-scale anchor restriction. -/
theorem gaussianTiltMean_unbounded_linear_rawEnvelope
    (a p c K R : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 1 ≤ R)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hβ : ‖β‖ ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : conditioningTailFactor c K R ≤ 1 / 2) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hsmall : a * p * R ^ 2 ≤ 1 / 32) (hgauss : a * p ^ 2 ≤ c / 8) :
    MemLp (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
        Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (72 * a * p * R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
          conditioningRawErrorSum c K R a p (‖β‖ ^ 2)) := by
  have h := gaussianTiltMean_unbounded_linear_precision a p c K R ha hp hc hK1 (by linarith)
    β r U hU hβ hexp hK hE hcenter (by linarith) hgauss
  have herr := (conditioning_actual_error_terms_le hc hK1 hR hp ha (sq_nonneg ‖β‖) hsmall).2.1
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  dsimp [conditioningCovarianceError, conditioningTailFactor, conditioningInversePartitionEnvelope,
    conditioningGaussianTailEnvelope] at herr
  convert add_le_add (le_rfl : 72 * a * p * R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤
    72 * a * p * R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) herr using 1; ring

/-- The actual trace correction is absorbed by its existing budget using sqrt(a)≤1. -/
theorem gaussianTiltMean_unbounded_odd_trace_rawEnvelope
    (a p c K R L : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hR : 0 ≤ R) (hL1 : 1 ≤ L) (hLR : L ≤ R ^ 2)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hβ : ‖β‖ ^ 2 ≤ L)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : conditioningTailFactor c K R ≤ 1 / 2) (herror : conditioningCovarianceError c K R ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hsmall : a * p * R ^ 2 ≤ 1 / 32) (hgauss : a * p ^ 2 ≤ c / 32) (haone : a ≤ 1) :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
        ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (256 * p * L +
          conditioningRawErrorSum c K R a p (‖β‖ ^ 2) / Real.sqrt a) := by
  have h := gaussianTiltMean_unbounded_odd_trace_precision_tail a p c K R L ha hp hc hK1 hR hL1 hLR
    β r U hU hβ hexp hK hE herror hcenter hcov hsmall hgauss
  have hR1 : 1 ≤ R := by nlinarith
  have herr := (conditioning_actual_error_terms_le hc hK1 hR1 hp ha (sq_nonneg ‖β‖) hsmall).2.2
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hs : Real.sqrt a ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt haone
  have hη : 0 ≤ conditioningCovarianceError c K R := by
    unfold conditioningCovarianceError conditioningTailFactor
    positivity
  have hscale := mul_le_mul_of_nonneg_right hs hη
  simp only [one_mul] at hscale
  have hscaled := (add_le_add hscale le_rfl).trans herr
  have hdiv := div_le_div_of_nonneg_right hscaled (Real.sqrt_nonneg a)
  rw [add_div, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ha).ne'] at hdiv
  dsimp [conditioningCovarianceError, conditioningTailFactor,
    conditioningInversePartitionEnvelope, conditioningGaussianTailEnvelope] at hdiv
  convert add_le_add (le_rfl : 256 * p * L ≤ 256 * p * L) hdiv using 1; ring

end SqrtDiffusion.Posterior
