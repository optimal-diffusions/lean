import SqrtDiffusion.Posterior.GaussianTiltBounds
import SqrtDiffusion.Posterior.GaussianTiltMean

/-! # Scalar projections of the actual even posterior mean -/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem gaussianEvenPart_inner_evenMean (r : EuclideanSpace ℝ ι)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι) :
    gaussianEvenPart (fun x => ⟪r, M x⟫) g = ⟪r, gaussianEvenPart M g⟫ := by
  simp only [gaussianEvenPart, inner_smul_right, inner_add_right, smul_eq_mul]

theorem bounded_gaussianTilt_projection_even (t p : ℝ) (hp : 2 ≤ p)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R A L : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hprojection : ∀ᵐ ω ∂μ, |⟪r, U ω⟫| ≤ A)
    (hsmall : t ^ 2 * p * R ^ 2 ≤ 1 / 2)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ (t ^ 2) t β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ (t ^ 2) t β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal (144 * t ^ 2 * p * A * L) := by
  let M := gaussianTiltMean μ (t ^ 2) t β U
  let N := gaussianWeightedNumerator μ t (fun ω => ⟪r, U ω⟫ * Real.exp (t ^ 2 * ⟪β, U ω⟫)) U
  let Z := gaussianTiltPartition μ (t ^ 2) t β U
  have hproj : (fun g => ⟪r, M g⟫) = fun g => N g / Z g := by
    funext g
    rw [inner_gaussianTiltMean (t ^ 2) t β U g r hUmeas R hR hUbound]
    congr 1
    unfold gaussianWeightedNumerator
    apply integral_congr_ae
    filter_upwards [] with ω
    ring
  have heven : (fun g => ⟪r, gaussianEvenPart M g⟫) =
      gaussianEvenPart (fun g => N g / Z g) := by
    funext g
    rw [← gaussianEvenPart_inner_evenMean r M g, hproj]
  have hprojcenter : ∫ ω, ⟪r, U ω⟫ ∂μ = 0 := by
    rw [integral_inner (integrable_bounded_signal U hUmeas R hUbound) r,
      hcenter, inner_zero_right]
  have h := bounded_gaussianTilt_even_scalar t p hp β U (fun ω => ⟪r, U ω⟫) hUmeas
    (by fun_prop) R A L hR hA hL hLR hβ hUbound hcenter hprojection hprojcenter hsmall hcov
  rw [heven]
  exact h

theorem bounded_gaussianTilt_projection_even_radius_sq (t p : ℝ) (hp : 2 ≤ p)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hprojection : ∀ᵐ ω ∂μ, |⟪r, U ω⟫| ≤ R ^ 2)
    (hsmall : t ^ 2 * p * R ^ 2 ≤ 1 / 2)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ (t ^ 2) t β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean μ (t ^ 2) t β U) g⟫)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal (144 * t ^ 2 * p * R ^ 2 * L) :=
  bounded_gaussianTilt_projection_even t p hp β r U hUmeas R (R ^ 2) L hR (sq_nonneg R) hL hLR
    hβ hUbound hcenter hprojection hsmall hcov

end SqrtDiffusion.Posterior
