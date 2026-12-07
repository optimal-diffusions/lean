import SqrtDiffusion.Posterior.GaussianAnchoredLinearization
import SqrtDiffusion.Posterior.GaussianTiltProjection
import SqrtDiffusion.Posterior.GaussianTraceAssembly

/-! # Explicit precision consumers of the bounded Gaussian vector estimates -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At the actual precision `a`, the bounded anchored linear error has its
`a p R ‖Σ‖_F` scale. This generic consumer retains the full anchor radius. -/
theorem gaussianTiltMean_bounded_linear_error_precision (a p : ℝ) (ha : 0 < a) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (R : ℝ) (hR : 0 ≤ R) (hβ : ‖β‖ ≤ R) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : a * p * R ^ 2 ≤ 1 / 4) :
    MemLp (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g -
        Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (36 * a * p * R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U))) := by
  let t := Real.sqrt a * Real.sqrt (4 * p - 1)
  let ρ := 1 / Real.sqrt (4 * p - 1)
  have hn : 0 < 4 * p - 1 := by linarith
  have hspos : 0 < Real.sqrt (4 * p - 1) := Real.sqrt_pos.mpr hn
  have hs : 1 ≤ Real.sqrt (4 * p - 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ 4 * p - 1 by linarith)
  have hρpos : 0 < ρ := one_div_pos.mpr hspos
  have hρ : |ρ| ≤ 1 := by rw [abs_of_pos hρpos]; dsimp [ρ]; rw [div_le_iff₀ hspos]; linarith
  have hρp : (4 * p - 1) * ρ ^ 2 ≤ 1 := by
    have heq : (4 * p - 1) * ρ ^ 2 = 1 := by
      dsimp [ρ]
      rw [div_pow, Real.sq_sqrt hn.le]
      field_simp
    exact heq.le
  have ht : t ^ 2 = a * (4 * p - 1) := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hn.le]
  have htsmall : t ^ 2 * R ^ 2 ≤ 1 := by
    rw [ht]
    nlinarith [mul_nonneg ha.le (sq_nonneg R)]
  have htr : t * ρ = Real.sqrt a := by
    dsimp [t, ρ]
    field_simp
  have h := gaussianTiltMean_linear_error_hypercontractive t ρ p hp hρ hρp β U hU
    R hR hβ hUbound hcenter htsmall
  rw [htr, Real.sq_sqrt ha.le] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [ht]
  have hfactor : 9 * (a * (4 * p - 1)) ≤ 36 * a * p := by nlinarith
  have hnF : 0 ≤ R * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hfactor hnF]

/-- The even projection consumer uses its own covariance-scale anchor. -/
theorem gaussianTiltMean_bounded_even_projection_precision (a p : ℝ) (ha : 0 < a) (hp : 2 ≤ p)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hprojection : ∀ᵐ ω ∂μ, |⟪r, U ω⟫| ≤ R ^ 2)
    (hsmall : a * p * R ^ 2 ≤ 1 / 4)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal (144 * a * p * R ^ 2 * L) := by
  have hs : (Real.sqrt a) ^ 2 * p * R ^ 2 ≤ 1 / 2 := by rw [Real.sq_sqrt ha.le]; linarith
  have h := bounded_gaussianTilt_projection_even_radius_sq (Real.sqrt a) p hp β r U hU
    R L hR hL hLR hβ hUbound hcenter hprojection hs hcov
  simpa only [Real.sq_sqrt ha.le] using h

/-- The odd trace consumer uses its own covariance-scale anchor and the actual
second-moment diagonal sum. -/
theorem gaussianTiltMean_bounded_odd_trace_precision (a p : ℝ) (ha : 0 < a) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : a * p * R ^ 2 ≤ 1 / 4)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean μ a (Real.sqrt a) β U) g⟫ / Real.sqrt a -
      ∑ i, secondMomentMatrix (μ := μ) U i i) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (64 * p * L) := by
  have hs : (Real.sqrt a) ^ 2 * p * R ^ 2 ≤ 1 / 2 := by rw [Real.sq_sqrt ha.le]; linarith
  have h := bounded_gaussianTilt_trace_odd_matrix (Real.sqrt a) p (ne_of_gt (Real.sqrt_pos.mpr ha)) hp
    β U hU R L hR hL hLR hβ hUbound hcenter hs hcov
  simpa only [Real.sq_sqrt ha.le] using h

end SqrtDiffusion.Posterior
