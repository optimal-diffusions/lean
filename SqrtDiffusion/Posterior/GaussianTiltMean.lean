import SqrtDiffusion.Posterior.GaussianTiltQuotient

/-! # The actual anchored Gaussian posterior mean -/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Actual normalized Bochner mean; its anchor coefficient is independent of the amplitude. -/
def gaussianTiltMean (μ : Measure Ω) (a t : ℝ) (β : E) (U : Ω → E) (g : E) : E :=
  (gaussianTiltPartition μ a t β U g)⁻¹ •
    ∫ ω, (Real.exp (a * ⟪β, U ω⟫) * gaussianExponential t g (U ω)) • U ω ∂μ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem ae_abs_anchorWeight_le_exp (a : ℝ) (β : E) (U : Ω → E) (R : ℝ)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, |Real.exp (a * ⟪β, U ω⟫)| ≤ Real.exp (|a| * ‖β‖ * R) := by
  filter_upwards [hUbound] with ω hω
  rw [Real.abs_exp]
  apply Real.exp_monotone
  calc
    _ ≤ |a * ⟪β, U ω⟫| := le_abs_self _
    _ = |a| * |⟪β, U ω⟫| := abs_mul _ _
    _ ≤ |a| * (‖β‖ * R) := by
      gcongr
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
    _ = _ := by ring

theorem integrable_bounded_weighted_gaussianVector_section (t : ℝ) (g : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun ω => (w ω * gaussianExponential t g (U ω)) • U ω) μ := by
  refine (integrable_const (μ := μ) (W * Real.exp (|t| * R * ‖g‖) * R)).mono'
    (by unfold gaussianExponential; fun_prop) ?_
  filter_upwards [hUbound, hwbound] with ω hu hw
  rw [norm_smul, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul hw (norm_gaussianExponential_le t R hR g (U ω) hu)
    (norm_nonneg _) hW) hu (norm_nonneg _) (by positivity)

theorem integral_inner_weighted_gaussianVector (t : ℝ) (g v : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    ⟪v, ∫ ω, (w ω * gaussianExponential t g (U ω)) • U ω ∂μ⟫ =
      gaussianWeightedNumerator μ t (fun ω => w ω * ⟪v, U ω⟫) U g := by
  rw [← integral_inner (integrable_bounded_weighted_gaussianVector_section t g U w
    hUmeas hwmeas R W hR hW hUbound hwbound) v]
  unfold gaussianWeightedNumerator
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [inner_smul_right]
  ring

theorem inner_gaussianTiltMean (a t : ℝ) (β : E) (U : Ω → E) (g v : E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    ⟪v, gaussianTiltMean μ a t β U g⟫ =
      gaussianWeightedNumerator μ t (fun ω => Real.exp (a * ⟪β, U ω⟫) * ⟪v, U ω⟫) U g /
        gaussianTiltPartition μ a t β U g := by
  unfold gaussianTiltMean
  rw [inner_smul_right, integral_inner_weighted_gaussianVector t g v U _ hUmeas (by fun_prop)
    R (Real.exp (|a| * ‖β‖ * R)) hR (Real.exp_nonneg _) hUbound
      (ae_abs_anchorWeight_le_exp a β U R hUbound)]
  rw [div_eq_mul_inv]
  ring

theorem measurable_gaussianTiltMean (a t : ℝ) (β : E) (U : Ω → E)
    (hUmeas : Measurable U) : Measurable (gaussianTiltMean μ a t β U) := by
  have hV : Measurable (fun g : E => ∫ ω,
      (Real.exp (a * ⟪β, U ω⟫) * gaussianExponential t g (U ω)) • U ω ∂μ) := by
    have h : StronglyMeasurable (fun z : E × Ω =>
        (Real.exp (a * ⟪β, U z.2⟫) * gaussianExponential t z.1 (U z.2)) • U z.2) := by
      unfold gaussianExponential
      fun_prop
    exact h.integral_prod_right'.measurable
  have hZ : Measurable (gaussianTiltPartition μ a t β U) :=
    measurable_gaussianWeightedNumerator t U _ hUmeas (by fun_prop)
  unfold gaussianTiltMean
  fun_prop

end SqrtDiffusion.Posterior
