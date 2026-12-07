import SqrtDiffusion.Posterior.GaussianKernel

/-! # Arbitrary-law scalar Gaussian replicas

The joint absolute-integrability hypothesis is the Fubini prerequisite,
not an assumed Gaussian kernel identity.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section WeightedReplicas

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]

/-- Scalar likelihood numerator for an arbitrary signal law and signed weight. -/
def gaussianWeightedNumerator (t : ℝ) (w : Ω → ℝ) (U : Ω → E) (g : E) : ℝ :=
  ∫ ω, w ω * gaussianExponential t g (U ω) ∂μ

/-- Replica identity for an arbitrary signal law, with the joint absolute
integrability needed for Fubini displayed explicitly. -/
theorem integral_sq_gaussianWeightedNumerator (t : ℝ) (w : Ω → ℝ) (U : Ω → E)
    (hjoint : Integrable (fun z : E × (Ω × Ω) =>
      (w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianExponential t z.1 (U z.2.2)))
      ((stdGaussian E).prod (μ.prod μ))) :
    ∫ g, (gaussianWeightedNumerator μ t w U g) ^ 2 ∂stdGaussian E =
      ∫ ω, (w ω.1 * w ω.2) * Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) ∂μ.prod μ := by
  have heq (g : E) : (gaussianWeightedNumerator μ t w U g) ^ 2 =
      ∫ ω, (w ω.1 * gaussianExponential t g (U ω.1)) *
        (w ω.2 * gaussianExponential t g (U ω.2)) ∂μ.prod μ := by
    rw [integral_prod_mul (fun ω => w ω * gaussianExponential t g (U ω))
      (fun ω => w ω * gaussianExponential t g (U ω))]
    simp only [gaussianWeightedNumerator, pow_two]
  simp_rw [heq]
  rw [integral_integral_swap hjoint]
  apply integral_congr_ae
  filter_upwards [] with ω
  have hfactor (g : E) :
      (w ω.1 * gaussianExponential t g (U ω.1)) *
          (w ω.2 * gaussianExponential t g (U ω.2)) =
        (w ω.1 * w ω.2) *
          (gaussianExponential t g (U ω.1) * gaussianExponential t g (U ω.2)) := by ring
  simp_rw [hfactor]
  rw [integral_const_mul, integral_gaussianExponential_mul]

end WeightedReplicas

end SqrtDiffusion.Posterior
