import SqrtDiffusion.Posterior.TiltConditioningPrecision
import SqrtDiffusion.Posterior.TiltConditioningLinearPrecision
import SqrtDiffusion.Posterior.TiltConditioningRatioLp

/-! # Actual unbounded Gaussian precision estimates with explicit conditioning errors -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

section Difference
variable (a p c K R : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : a * p ^ 2 ≤ c / 8)
include ha hp hc hK1 hR hU hexp hK hE hcenter hsmall

/-- The actual full/restricted vector comparison at precision a has an explicit natural-moment floor. -/
theorem gaussianTiltMean_conditioning_vector_difference_precision :
    MemLp (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
      gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
        gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.exp (2 * a * K / c) * (Real.sqrt (2 * p / c) + R) *
          Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c)) := by
  have hcut := tiltConditioning_cutoff_of_exp_le_half c K R hE
  have hcut' : K + Real.log 2 ≤ c * R ^ 2 := by
    nlinarith [mul_nonneg hc.le (sq_nonneg R)]
  have ht4 : (Real.sqrt a) ^ 4 = a ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt ha.le]
  have h := gaussianTiltMean_sub_tiltConditioning_memLp_bound (Real.sqrt a) p c K R hp hc hR
    (by rwa [Real.sq_sqrt ha.le]) β r U hU hcenter hexp hK hcut'
  simp only [Real.sq_sqrt ha.le, ht4] at h
  have hI := integral_tiltConditioning_norm_sq_le r U hU c K hc hK1 hexp hK
  have hJ : Real.exp (a * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) ≤ Real.exp (2 * a * K / c) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ a * (4 * K / c) / 2 := by gcongr
      _ = _ := by ring
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr

/-- The residual comparison retains the discarded denominator and avoids any residual norm. -/
theorem gaussianTiltMean_conditioning_residual_difference_precision :
    MemLp (fun g => ⟪r, gaussianTiltMean μ a (Real.sqrt a) β U g -
      gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪r, gaussianTiltMean μ a (Real.sqrt a) β U g -
        gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U g⟫)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.exp (2 * a * K / c) * (4 * p / c + R ^ 2) *
          Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c)) := by
  have hcut := tiltConditioning_cutoff_of_exp_le_half c K R hE
  have hcut' : K + Real.log 2 ≤ c * R ^ 2 := by
    nlinarith [mul_nonneg hc.le (sq_nonneg R)]
  have ht4 : (Real.sqrt a) ^ 4 = a ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt ha.le]
  have h := inner_gaussianTiltMean_sub_tiltConditioning_memLp_bound (Real.sqrt a) p c K R hp hc hR
    (by rwa [Real.sq_sqrt ha.le]) β r U hU hcenter hexp hK hcut'
  simp only [Real.sq_sqrt ha.le, ht4] at h
  have hI := integral_tiltConditioning_norm_sq_le r U hU c K hc hK1 hexp hK
  have hJ : Real.exp (a * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) ≤ Real.exp (2 * a * K / c) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ a * (4 * K / c) / 2 := by gcongr
      _ = _ := by ring
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr
end Difference

/-- Actual full even residual control, with every conditioning error explicit. -/
theorem gaussianTiltMean_unbounded_even_projection_precision
    (a p c K R L : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K)
    (hR : 0 ≤ R) (hL1 : 1 ≤ L) (hLR : L ≤ R ^ 2)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hβ : ‖β‖ ^ 2 ≤ L)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2)
    (herror : (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hsmall : a * p * R ^ 2 ≤ 1 / 16) (hgauss : a * p ^ 2 ≤ c / 8) :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (2304 * a * p * R ^ 2 * L + (4 / c) * Real.exp (K - c * R ^ 2 / 2) +
          Real.exp (2 * a * K / c) * (4 * p / c + R ^ 2) *
            Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c)) := by
  let M := gaussianTiltMean μ a (Real.sqrt a) β U
  let MA := gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U
  let F := fun g => ⟪r, M g - MA g⟫
  have hr := tiltConditioning_even_projection_precision_tail a p c K R L ha hp hc hK1 hR hL1 hLR
    β r U hU hβ hexp hK hE herror hcenter hcov hsmall
  have hd := gaussianTiltMean_conditioning_residual_difference_precision a p c K R ha hp hc hK1 hR
    β r U hU hexp hK hE hcenter hgauss
  have heq : (fun g => ⟪r, gaussianEvenPart M g⟫) =
      fun g => ⟪r, gaussianEvenPart MA g⟫ + gaussianEvenPart F g := by
    funext g
    dsimp [F]
    simp only [gaussianEvenPart, inner_smul_right, inner_add_right, inner_sub_right, smul_eq_mul]
    ring
  change MemLp (fun g => ⟪r, gaussianEvenPart M g⟫) _ _ ∧ eLpNorm (fun g => ⟪r, gaussianEvenPart M g⟫) _ _ ≤ _
  rw [heq]
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)
  refine ⟨hr.1.add (memLp_gaussianEvenPart F _ hd.1), ?_⟩
  calc
    _ ≤ eLpNorm (fun g => ⟪r, gaussianEvenPart MA g⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) +
        eLpNorm (gaussianEvenPart F) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := eLpNorm_add_le hp1
    _ ≤ ENNReal.ofReal (2304 * a * p * R ^ 2 * L + (4 / c) * Real.exp (K - c * R ^ 2 / 2)) +
        ENNReal.ofReal (Real.exp (2 * a * K / c) * (4 * p / c + R ^ 2) *
          Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c)) :=
      add_le_add hr.2 ((eLpNorm_gaussianEvenPart_le F _ hp1 hd.1.aestronglyMeasurable).trans hd.2)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Actual unbounded linearization preserves the full-radius anchor and all raw tail terms. -/
theorem gaussianTiltMean_unbounded_linear_precision
    (a p c K R : ℝ) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (hβ : ‖β‖ ≤ R)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hsmall : a * p * R ^ 2 ≤ 1 / 16) (hgauss : a * p ^ 2 ≤ c / 8) :
    MemLp (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
        Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (72 * a * p * R *
          (Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
            (14 * K / c) * Real.exp (K - c * R ^ 2 / 2)) +
          (2 / Real.sqrt c) * Real.exp (K - c * R ^ 2 / 2) +
          Real.sqrt a * Real.sqrt (p - 1) * ((14 * K / c) * Real.exp (K - c * R ^ 2 / 2)) +
          Real.exp (2 * a * K / c) * (Real.sqrt (2 * p / c) + R) *
            Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c)) := by
  let MA := gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U
  let M := gaussianTiltMean μ a (Real.sqrt a) β U
  let A := fun g => Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g
  have hr := tiltConditioning_linear_precision a p c K R ha hp hc hK1 hR β r U hU hβ hexp hK hE hcenter hsmall
  have hd := gaussianTiltMean_conditioning_vector_difference_precision a p c K R ha hp hc hK1 hR
    β r U hU hexp hK hE hcenter hgauss
  have hcut := tiltConditioning_cutoff_of_exp_le_half c K R hE
  have hcut' : K + Real.log 2 ≤ c * R ^ 2 := by
    nlinarith [mul_nonneg hc.le (sq_nonneg R)]
  have hm := norm_tiltConditioningMean_le r U hU c K R hc hR hexp hK hcut' hcenter
  have heq : (fun g => M g - A g) = fun g => (MA g - A g) + (M g - MA g) := by
    funext g
    module
  change MemLp (fun g => M g - A g) _ _ ∧ eLpNorm (fun g => M g - A g) _ _ ≤ _
  rw [heq]
  refine ⟨hr.1.add hd.1, ?_⟩
  calc
    _ ≤ eLpNorm (fun g => MA g - A g) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) +
        eLpNorm (fun g => M g - MA g) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
      eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))
    _ ≤ ENNReal.ofReal (72 * a * p * R *
        (Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) + (14 * K / c) * Real.exp (K - c * R ^ 2 / 2)) +
        (2 / Real.sqrt c) * Real.exp (K - c * R ^ 2 / 2) +
        Real.sqrt a * Real.sqrt (p - 1) * ((14 * K / c) * Real.exp (K - c * R ^ 2 / 2))) +
        ENNReal.ofReal (Real.exp (2 * a * K / c) * (Real.sqrt (2 * p / c) + R) *
          Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * ‖β‖ ^ 2 / c)) := by
      apply add_le_add (hr.2.trans (ENNReal.ofReal_le_ofReal ?_)) hd.2
      gcongr
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end SqrtDiffusion.Posterior
