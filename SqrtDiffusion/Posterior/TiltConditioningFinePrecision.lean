import SqrtDiffusion.Posterior.TiltConditioningActualEnvelope
import SqrtDiffusion.Posterior.TiltConditioningRadiusDischarge

/-! # Actual fine-precision Gaussian estimates with fully discharged conditioning errors -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

section Fine
variable (a p c K C₀ rate D : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c)
    (hrate : 0 ≤ rate) (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hprec : a * p ^ 2 * D ≤ conditioningPrecisionThreshold c (conditioningRadiusCoefficient c C₀ rate))
include ha hp hc hrate hD hK1 hKD hU hexp hK hcenter hprec

/-- The actual full-radius linear estimate has a sqrt(a)-prefactored tail at
arbitrary positive fine precision; no target error is a hypothesis. -/
theorem gaussianTiltMean_conditioning_fine_linear
    (hβ : ‖β‖ ≤ conditioningChosenRadius c C₀ rate D p a) :
    MemLp (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (72 * a * p * conditioningChosenRadius c C₀ rate D p a *
        Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) + Real.sqrt a * Real.exp (-rate * p)) := by
  let R := conditioningChosenRadius c C₀ rate D p a
  obtain ⟨_, hR, _, _, hgauss, hrad, _⟩ := conditioningChosenRadius_numerical_control hc hD hp ha hK1 hKD hprec
  obtain ⟨hE, _⟩ := conditioningChosenRadius_cutoffs hc hrate hD hp ha hK1 hKD hprec
  have hβ2 : ‖β‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg β]
  have herr := conditioningChosenRadius_raw_error_div_sqrt_le hc hD hp ha hK1 hKD (sq_nonneg ‖β‖) hβ2 hprec
  have hraw : conditioningRawErrorSum c K R a p (‖β‖ ^ 2) ≤ Real.sqrt a * Real.exp (-rate * p) := by
    have h := (div_le_iff₀ (Real.sqrt_pos.mpr ha)).mp herr
    nlinarith
  have h := gaussianTiltMean_unbounded_linear_rawEnvelope a p c K R ha hp hc hK1 hR
    β r U hU hβ hexp hK hE hcenter hrad (by linarith)
  exact ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hraw))⟩

/-- The normalized actual linear error consumes the same proved tail directly. -/
theorem gaussianTiltMean_conditioning_fine_normalized_linear
    (hβ : ‖β‖ ≤ conditioningChosenRadius c C₀ rate D p a) :
    MemLp (fun g => (Real.sqrt a)⁻¹ • gaussianTiltMean μ a (Real.sqrt a) β U g -
      gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => (Real.sqrt a)⁻¹ • gaussianTiltMean μ a (Real.sqrt a) β U g -
      gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (72 * Real.sqrt a * p * conditioningChosenRadius c C₀ rate D p a *
        Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) + Real.exp (-rate * p)) := by
  let F := fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
    Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g
  have h := gaussianTiltMean_conditioning_fine_linear a p c K C₀ rate D ha hp hc hrate hD hK1 hKD
    β r U hU hexp hK hcenter hprec hβ
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have heq : (Real.sqrt a)⁻¹ • F = (fun g => (Real.sqrt a)⁻¹ • gaussianTiltMean μ a (Real.sqrt a) β U g -
      gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g) := by
    funext g
    simp only [Pi.smul_apply, F, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨heq ▸ h.1.const_smul (Real.sqrt a)⁻¹, ?_⟩
  rw [← heq, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_pos.mpr hs).le]
  apply (mul_le_mul le_rfl h.2 (zero_le) (zero_le)).trans_eq
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hs).le]
  congr 1
  have hcancel : (Real.sqrt a)⁻¹ * a = Real.sqrt a := by
    calc
      _ = (Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a) := by rw [Real.mul_self_sqrt ha.le]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  calc
    _ = 72 * ((Real.sqrt a)⁻¹ * a) * p * conditioningChosenRadius c C₀ rate D p a *
        Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        ((Real.sqrt a)⁻¹ * Real.sqrt a) * Real.exp (-rate * p) := by ring
    _ = _ := by rw [hcancel, inv_mul_cancel₀ hs.ne', one_mul]

/-- Actual even residual control with every radius, covariance and tail cutoff
proved from fixed constants and the supplied exponential moment. -/
theorem gaussianTiltMean_conditioning_fine_even_projection (L : ℝ) (hL1 : 1 ≤ L)
    (hLR : L ≤ (conditioningChosenRadius c C₀ rate D p a) ^ 2) (hβ : ‖β‖ ^ 2 ≤ L)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (2304 * a * p * (conditioningChosenRadius c C₀ rate D p a) ^ 2 * L +
        Real.sqrt a * Real.exp (-rate * p)) := by
  let R := conditioningChosenRadius c C₀ rate D p a
  obtain ⟨_, hR, _, _, hgauss, hrad, _⟩ := conditioningChosenRadius_numerical_control hc hD hp ha hK1 hKD hprec
  obtain ⟨hE, hη⟩ := conditioningChosenRadius_cutoffs hc hrate hD hp ha hK1 hKD hprec
  have herr := conditioningChosenRadius_raw_error_div_sqrt_le hc hD hp ha hK1 hKD
    (sq_nonneg ‖β‖) (hβ.trans hLR) hprec
  have hraw : conditioningRawErrorSum c K R a p (‖β‖ ^ 2) ≤ Real.sqrt a * Real.exp (-rate * p) := by
    have h := (div_le_iff₀ (Real.sqrt_pos.mpr ha)).mp herr
    nlinarith
  have h := gaussianTiltMean_unbounded_even_projection_rawEnvelope a p c K R L ha hp hc hK1
    (by linarith) hL1 hLR β r U hU hβ hexp hK hE (hη.trans hL1) hcenter hcov hrad (by linarith)
  exact ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hraw))⟩

/-- The actual odd trace has an exponentially small divided error even for
arbitrarily small positive precision, using the logarithmic radius. -/
theorem gaussianTiltMean_conditioning_fine_odd_trace (L : ℝ) (hL1 : 1 ≤ L)
    (hLR : L ≤ (conditioningChosenRadius c C₀ rate D p a) ^ 2) (hβ : ‖β‖ ^ 2 ≤ L)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (256 * p * L + Real.exp (-rate * p)) := by
  let R := conditioningChosenRadius c C₀ rate D p a
  obtain ⟨haone, hR, _, _, hgauss, hrad, _⟩ := conditioningChosenRadius_numerical_control hc hD hp ha hK1 hKD hprec
  obtain ⟨hE, hη⟩ := conditioningChosenRadius_cutoffs hc hrate hD hp ha hK1 hKD hprec
  have herr := conditioningChosenRadius_raw_error_div_sqrt_le hc hD hp ha hK1 hKD
    (sq_nonneg ‖β‖) (hβ.trans hLR) hprec
  have h := gaussianTiltMean_unbounded_odd_trace_rawEnvelope a p c K R L ha hp hc hK1
    (by linarith) hL1 hLR β r U hU hβ hexp hK hE (hη.trans hL1) hcenter hcov hrad hgauss haone
  exact ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl herr))⟩
end Fine

end SqrtDiffusion.Posterior
