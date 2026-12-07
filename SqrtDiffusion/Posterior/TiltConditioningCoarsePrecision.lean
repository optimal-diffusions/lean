import SqrtDiffusion.Posterior.TiltConditioningFinePrecision

/-! # Actual coarse-scale precision consumers with an explicit precision floor -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

/-- A comparison bound for the proved fine radius under a coarse precision floor.
This is not a larger eligible anchor radius for the fine theorem. -/
def conditioningCoarseComparisonRadius (c C₀ rate D p B : ℝ) : ℝ :=
  Real.sqrt (conditioningRadiusCoefficient c C₀ rate * (1 + B) * (D + p))

private theorem conditioningChosenRadius_coarse_comparison {c C₀ rate D p a B : ℝ}
    (hc : 0 < c) (hD : 1 ≤ D) (hp : 2 ≤ p) (ha : 0 < a) (haone : a ≤ 1)
    (hB : 0 ≤ B) (hfloor : Real.exp (-B * p) ≤ a) :
    conditioningCoarseRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p ≤
      (conditioningChosenRadius c C₀ rate D p a) ^ 2 ∧
      conditioningChosenRadius c C₀ rate D p a ≤ conditioningCoarseComparisonRadius c C₀ rate D p B := by
  have hC := (conditioningRadiusCoefficient_control (C₀ := C₀) (rate := rate) hc).1
  have hR : 0 ≤ conditioningChosenRadius c C₀ rate D p a := Real.sqrt_nonneg _
  have hsq : (conditioningChosenRadius c C₀ rate D p a) ^ 2 =
      conditioningFineRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p a :=
    Real.sq_sqrt (conditioningFineRadiusSq_nonneg (by linarith) (by linarith) (by linarith) ha haone)
  have hcmp := conditioningFineRadiusSq_le_coarse_scale (C := conditioningRadiusCoefficient c C₀ rate) (D := D) (p := p) (a := a) (B := B)
    (by linarith) (by linarith) (by linarith) hB hfloor
  rw [← hsq] at hcmp
  constructor
  · rw [hsq]
    have hlog := log_inverse_precision_nonneg ha haone
    have hmul := mul_nonneg (show 0 ≤ conditioningRadiusCoefficient c C₀ rate by linarith) hlog
    unfold conditioningCoarseRadiusSq conditioningFineRadiusSq
    nlinarith
  · exact (Real.le_sqrt hR (by positivity)).2 hcmp

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
section Coarse
variable (a p c K C₀ rate D B : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c)
    (hrate : 0 ≤ rate) (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (hB : 0 ≤ B) (hfloor : Real.exp (-B * p) ≤ a)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hprec : a * p ^ 2 * D ≤ conditioningPrecisionThreshold c (conditioningRadiusCoefficient c C₀ rate))
include ha hp hc hrate hD hK1 hKD hB hfloor hU hexp hK hcenter hprec

/-- Actual coarse linearization retains the full base-coarse anchor sqrt(C(D+p)), while its
coarse comparison radius bounds the proved fine radius in the leading term. -/
theorem gaussianTiltMean_conditioning_coarse_linear (hβ : ‖β‖ ≤ Real.sqrt (conditioningCoarseRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p)) :
    MemLp (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (72 * a * p * conditioningCoarseComparisonRadius c C₀ rate D p B *
        Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) + Real.sqrt a * Real.exp (-rate * p)) := by
  have haone := (conditioningChosenRadius_numerical_control (rate := rate) hc hD hp ha hK1 hKD hprec).1
  obtain ⟨hanchor, hR⟩ := conditioningChosenRadius_coarse_comparison (C₀ := C₀) (rate := rate) hc hD hp ha haone hB hfloor
  have h := gaussianTiltMean_conditioning_fine_linear a p c K C₀ rate D ha hp hc hrate hD hK1 hKD
    β r U hU hexp hK hcenter hprec (hβ.trans ((Real.sqrt_le_left (Real.sqrt_nonneg _)).2 hanchor))
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr

/-- The normalized actual coarse linear estimate has the same direct exponential remainder. -/
theorem gaussianTiltMean_conditioning_coarse_normalized_linear (hβ : ‖β‖ ≤ Real.sqrt (conditioningCoarseRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p)) :
    MemLp (fun g => (Real.sqrt a)⁻¹ • gaussianTiltMean μ a (Real.sqrt a) β U g -
      gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => (Real.sqrt a)⁻¹ • gaussianTiltMean μ a (Real.sqrt a) β U g -
      gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (72 * Real.sqrt a * p * conditioningCoarseComparisonRadius c C₀ rate D p B *
        Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) + Real.exp (-rate * p)) := by
  have haone := (conditioningChosenRadius_numerical_control (rate := rate) hc hD hp ha hK1 hKD hprec).1
  obtain ⟨hanchor, hR⟩ := conditioningChosenRadius_coarse_comparison (C₀ := C₀) (rate := rate) hc hD hp ha haone hB hfloor
  have h := gaussianTiltMean_conditioning_fine_normalized_linear a p c K C₀ rate D ha hp hc hrate hD hK1 hKD
    β r U hU hexp hK hcenter hprec (hβ.trans ((Real.sqrt_le_left (Real.sqrt_nonneg _)).2 hanchor))
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr

/-- Actual coarse even residual control uses its natural covariance-scale anchor. -/
theorem gaussianTiltMean_conditioning_coarse_even_projection (L : ℝ) (hL1 : 1 ≤ L)
    (hLD : L ≤ conditioningCoarseRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p) (hβ : ‖β‖ ^ 2 ≤ L)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (2304 * a * p * (conditioningCoarseComparisonRadius c C₀ rate D p B) ^ 2 * L +
        Real.sqrt a * Real.exp (-rate * p)) := by
  have haone := (conditioningChosenRadius_numerical_control (rate := rate) hc hD hp ha hK1 hKD hprec).1
  obtain ⟨hbase, hR⟩ := conditioningChosenRadius_coarse_comparison (C₀ := C₀) (rate := rate) hc hD hp ha haone hB hfloor
  have h := gaussianTiltMean_conditioning_fine_even_projection a p c K C₀ rate D ha hp hc hrate hD hK1 hKD
    β r U hU hexp hK hcenter hprec L hL1 (hLD.trans hbase) hβ hcov
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hRnonneg : 0 ≤ conditioningChosenRadius c C₀ rate D p a := Real.sqrt_nonneg _
  gcongr

/-- Actual coarse odd-trace control includes the required precision floor and all moments. -/
theorem gaussianTiltMean_conditioning_coarse_odd_trace (L : ℝ) (hL1 : 1 ≤ L)
    (hLD : L ≤ conditioningCoarseRadiusSq (conditioningRadiusCoefficient c C₀ rate) D p) (hβ : ‖β‖ ^ 2 ≤ L)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (256 * p * L + Real.exp (-rate * p)) := by
  have haone := (conditioningChosenRadius_numerical_control (rate := rate) hc hD hp ha hK1 hKD hprec).1
  obtain ⟨hbase, _⟩ := conditioningChosenRadius_coarse_comparison (C₀ := C₀) (rate := rate) hc hD hp ha haone hB hfloor
  have h := gaussianTiltMean_conditioning_fine_odd_trace a p c K C₀ rate D ha hp hc hrate hD hK1 hKD
    β r U hU hexp hK hcenter hprec L hL1 (hLD.trans hbase) hβ hcov
  exact h
end Coarse

end SqrtDiffusion.Posterior
