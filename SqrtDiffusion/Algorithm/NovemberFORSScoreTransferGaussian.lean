import SqrtDiffusion.Posterior.GaussianTranslationDensity

/-! # Change of mean at fixed isotropic variance

The affine Gaussian and its first two likelihood moments below are used for
the change-of-reference step in the score-transfer argument. -/

noncomputable section

open MeasureTheory ProbabilityTheory SqrtDiffusion.Posterior
open scoped ENNReal RealInnerProductSpace

namespace SqrtDiffusion.Simulation.CCDR

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Gaussian law with mean `m` and isotropic covariance `τ I` for `τ ≥ 0`. -/
def forsGaussian (m : E) (τ : ℝ) : Measure E :=
  (stdGaussian E).map (fun z => m + Real.sqrt τ • z)

instance (m : E) (τ : ℝ) : IsProbabilityMeasure (forsGaussian m τ) :=
  (Measure.isProbabilityMeasure_map_iff (f := fun z : E => m + Real.sqrt τ • z)
    (by fun_prop)).mpr inferInstance

/-- Likelihood of the Gaussian of mean `m₀` relative to that of mean `m₁`. -/
def forsGaussianShiftWeight (m₀ m₁ : E) (τ : ℝ) (x : E) : ℝ :=
  gaussianExponential 1 ((Real.sqrt τ)⁻¹ • (x - m₁)) ((Real.sqrt τ)⁻¹ • (m₀ - m₁))

theorem forsGaussianShiftWeight_measurable (m₀ m₁ : E) (τ : ℝ) :
    Measurable (forsGaussianShiftWeight m₀ m₁ τ) := by
  unfold forsGaussianShiftWeight gaussianExponential
  fun_prop

theorem forsGaussianShiftWeight_pos (m₀ m₁ : E) (τ : ℝ) (x : E) :
    0 < forsGaussianShiftWeight m₀ m₁ τ x :=
  Real.exp_pos _

private def forsGaussianAffine (m : E) {τ : ℝ} (hτ : 0 < τ) : E ≃ᵐ E where
  toFun z := m + Real.sqrt τ • z
  invFun x := (Real.sqrt τ)⁻¹ • (x - m)
  left_inv := by
    intro z
    simp [smul_smul, (Real.sqrt_pos.mpr hτ).ne']
  right_inv := by
    intro x
    simp [smul_smul, (Real.sqrt_pos.mpr hτ).ne']
  measurable_toFun := by
    change Measurable (fun z : E => m + Real.sqrt τ • z)
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : E => (Real.sqrt τ)⁻¹ • (x - m))
    fun_prop

/-- The affine Gaussian shift has exactly the displayed physical-space density. -/
theorem forsGaussian_eq_withDensity_shift (m₀ m₁ : E) {τ : ℝ} (hτ : 0 < τ) :
    forsGaussian m₀ τ = (forsGaussian m₁ τ).withDensity
      (fun x => ENNReal.ofReal (forsGaussianShiftWeight m₀ m₁ τ x)) := by
  let v : E := (Real.sqrt τ)⁻¹ • (m₀ - m₁)
  let e := forsGaussianAffine m₁ hτ
  have he (g : E) : e (v + g) = m₀ + Real.sqrt τ • g := by
    change m₁ + Real.sqrt τ • ((Real.sqrt τ)⁻¹ • (m₀ - m₁) + g) = _
    rw [smul_add, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hτ).ne', one_smul]
    abel
  calc
    forsGaussian m₀ τ = ((stdGaussian E).map (fun g => v + g)).map e := by
      rw [Measure.map_map e.measurable (by fun_prop)]
      unfold forsGaussian
      congr 1
      funext g
      exact (he g).symm
    _ = _ := by
      rw [map_add_stdGaussian_eq_withDensity, Channel.map_withDensity_equiv _ _ _
        (by unfold gaussianExponential; fun_prop)]
      rfl

private theorem forsGaussianShiftWeight_pull (m₀ m₁ : E) {τ : ℝ} (hτ : 0 < τ) (g : E) :
    forsGaussianShiftWeight m₀ m₁ τ (m₁ + Real.sqrt τ • g) =
      gaussianExponential 1 g ((Real.sqrt τ)⁻¹ • (m₀ - m₁)) := by
  simp [forsGaussianShiftWeight, smul_smul, (Real.sqrt_pos.mpr hτ).ne']

theorem integrable_forsGaussianShiftWeight (m₀ m₁ : E) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (forsGaussianShiftWeight m₀ m₁ τ) (forsGaussian m₁ τ) := by
  unfold forsGaussian
  rw [integrable_map_measure (forsGaussianShiftWeight_measurable _ _ _).aestronglyMeasurable
    (by fun_prop)]
  simpa only [Function.comp_def, forsGaussianShiftWeight_pull m₀ m₁ hτ] using
    integrable_gaussianExponential 1 ((Real.sqrt τ)⁻¹ • (m₀ - m₁))

theorem integral_forsGaussianShiftWeight (m₀ m₁ : E) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x, forsGaussianShiftWeight m₀ m₁ τ x ∂forsGaussian m₁ τ = 1 := by
  unfold forsGaussian
  rw [integral_map (by fun_prop) (forsGaussianShiftWeight_measurable _ _ _).aestronglyMeasurable]
  simp only [forsGaussianShiftWeight_pull m₀ m₁ hτ, integral_gaussianExponential]

theorem integrable_forsGaussianShiftWeight_sq (m₀ m₁ : E) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x => forsGaussianShiftWeight m₀ m₁ τ x ^ 2) (forsGaussian m₁ τ) := by
  unfold forsGaussian
  rw [integrable_map_measure ((forsGaussianShiftWeight_measurable _ _ _).pow_const 2).aestronglyMeasurable
    (by fun_prop)]
  simpa only [Function.comp_def, forsGaussianShiftWeight_pull m₀ m₁ hτ, pow_two] using
    integrable_gaussianExponential_mul 1 ((Real.sqrt τ)⁻¹ • (m₀ - m₁)) ((Real.sqrt τ)⁻¹ • (m₀ - m₁))

theorem integral_forsGaussianShiftWeight_sq (m₀ m₁ : E) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x, forsGaussianShiftWeight m₀ m₁ τ x ^ 2 ∂forsGaussian m₁ τ =
      Real.exp (‖m₀ - m₁‖ ^ 2 / τ) := by
  unfold forsGaussian
  rw [integral_map (by fun_prop)
    ((forsGaussianShiftWeight_measurable _ _ _).pow_const 2).aestronglyMeasurable]
  simp only [forsGaussianShiftWeight_pull m₀ m₁ hτ, pow_two, integral_gaussianExponential_mul,
    one_mul, real_inner_self_eq_norm_sq]
  rw [← sq, ← sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt hτ.le]
  congr 1
  ring

end SqrtDiffusion.Simulation.CCDR
