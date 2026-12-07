import SqrtDiffusion.Channel.IntegralContinuity
import SqrtDiffusion.Channel.JointPolynomialDifferentiation
import SqrtDiffusion.Channel.UniformChannelMoments
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma continuousAt_noise_covarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (x g : E) :
    ContinuousAt (fun t => covarianceEnergy μ t (Real.exp t • x+g)) u := by
  have hZ : ContinuousAt (fun t : ℝ => (t,Real.exp t • x+g)) u := by fun_prop
  have hC : ContinuousAt (fun t => posteriorCovariance μ t (Real.exp t • x+g)) u :=
    (differentiableAt_posteriorCovariance_joint μ hμ u (Real.exp u • x+g)).continuousAt.comp (f := fun t => (t,Real.exp t • x+g)) hZ
  have hc : Continuous (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2) := by fun_prop
  exact operatorTrace.continuous.continuousAt.comp (hc.continuousAt.comp (hC.prodMk hC))
lemma covarianceEnergy_sq_le_covariance_fourth (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z : E) : (covarianceEnergy μ u z)^2 ≤
      ‖(operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ)‖^2 * ‖posteriorCovariance μ u z‖^4 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_covarianceEnergy_le μ u z) 2
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul] using h
lemma integrable_covarianceEnergy_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (fun z => (covarianceEnergy μ u z)^2) (outputLaw μ u) := by
  apply ((integrable_posteriorCovariance_norm_pow μ u 4).const_mul
    (‖(operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ)‖^2)).mono'
    ((measurable_covarianceEnergy μ u).pow_const 2).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_sq]
  exact covarianceEnergy_sq_le_covariance_fourth μ u z
lemma integral_covarianceEnergy_sq_le_gaussian (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : (∫ z, (covarianceEnergy μ u z)^2 ∂outputLaw μ u) ≤
      ‖(operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ)‖^2 *
        (2^9 * ∫ g : E, ‖g‖^8 ∂stdGaussian E) := by
  apply (integral_mono (integrable_covarianceEnergy_sq μ u)
    ((integrable_posteriorCovariance_norm_pow μ u 4).const_mul _)
    (fun z => covarianceEnergy_sq_le_covariance_fourth μ u z)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_covariance_norm_pow_le_gaussian μ u 4) (sq_nonneg _)
lemma integral_noise_covarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) :
    (∫ p : E × E, covarianceEnergy μ u (Real.exp u • p.1+p.2) ∂μ.prod (stdGaussian E)) =
      ∫ z, covarianceEnergy μ u z ∂outputLaw μ u := by
  have h := integral_posterior μ u (f := fun p : E × E => covarianceEnergy μ u p.1)
    ((measurable_covarianceEnergy μ u).comp measurable_fst).aestronglyMeasurable
    (integrable_joint_output_function μ u (measurable_covarianceEnergy μ u).stronglyMeasurable
      (integrable_covarianceEnergy μ u))
  simpa using h.symm
lemma integral_noise_covarianceEnergy_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) :
    (∫ p : E × E, (covarianceEnergy μ u (Real.exp u • p.1+p.2))^2 ∂μ.prod (stdGaussian E)) =
      ∫ z, (covarianceEnergy μ u z)^2 ∂outputLaw μ u := by
  have h := integral_posterior μ u (f := fun p : E × E => (covarianceEnergy μ u p.1)^2)
    (((measurable_covarianceEnergy μ u).pow_const 2).comp measurable_fst).aestronglyMeasurable
    (integrable_joint_output_function μ u ((measurable_covarianceEnergy μ u).pow_const 2).stronglyMeasurable
      (integrable_covarianceEnergy_sq μ u))
  simpa using h.symm
lemma continuousAt_integral_covarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    ContinuousAt (fun t => ∫ z, covarianceEnergy μ t z ∂outputLaw μ t) u := by
  have hc := T2IntegralContinuity.integrable_and_continuousAt_integral_of_locally_bdd_integral_sq
    (μ := μ.prod (stdGaussian E)) (t₀ := u)
    (f := fun t p => covarianceEnergy μ t (Real.exp t • p.1+p.2))
    (fun t => ((measurable_covarianceEnergy μ t).comp (by fun_prop)).aestronglyMeasurable)
    (show ∃ B : ℝ, ∀ᶠ t in nhds u,
      Integrable (fun p : E × E => (covarianceEnergy μ t (Real.exp t • p.1+p.2))^2) (μ.prod (stdGaussian E)) ∧
      (∫ p : E × E, (covarianceEnergy μ t (Real.exp t • p.1+p.2))^2 ∂μ.prod (stdGaussian E)) ≤ B from ?_)
    (Filter.Eventually.of_forall (fun p => continuousAt_noise_covarianceEnergy μ hμ u p.1 p.2))
  · simpa only [integral_noise_covarianceEnergy] using hc.2
  · refine ⟨‖(operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ)‖^2 * (2^9 * ∫ g : E, ‖g‖^8 ∂stdGaussian E), ?_⟩
    apply Filter.Eventually.of_forall
    intro t
    constructor
    · exact integrable_output_function_signal_noise μ t ((measurable_covarianceEnergy μ t).pow_const 2).stronglyMeasurable
        (integrable_covarianceEnergy_sq μ t)
    · rw [integral_noise_covarianceEnergy_sq]
      exact integral_covarianceEnergy_sq_le_gaussian μ t
lemma integral_noise_fluctuation_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    (∫ p : E × E, ‖posteriorFluctuation μ u (Real.exp u • p.1+p.2) p.1‖^n ∂μ.prod (stdGaussian E)) =
      ∫ z, ∫ x, ‖posteriorFluctuation μ u z x‖^n ∂posterior μ u z ∂outputLaw μ u := by
  exact (integral_posterior μ u (f := fun p : E × E => ‖posteriorFluctuation μ u p.1 p.2‖^n)
    ((((measurable_posteriorFluctuation μ).comp (((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd)).norm.pow_const n).aestronglyMeasurable)
    (integrable_joint_fluctuation_moment μ u n)).symm
lemma integral_noise_norm_sq_eq_trace (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) :
    (∫ p : E × E, ‖posteriorNoiseField μ u p.1 p.2‖^2 ∂μ.prod (stdGaussian E)) =
      ∫ z, operatorTrace (posteriorCovariance μ u z) ∂outputLaw μ u := by
  change (∫ p : E × E, ‖posteriorFluctuation μ u (Real.exp u • p.1+p.2) p.1‖^2 ∂μ.prod (stdGaussian E)) = _
  rw [integral_noise_fluctuation_moment]
  simp_rw [integral_posteriorFluctuation_norm_sq]
lemma continuousAt_integral_trace_posteriorCovariance (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) :
    ContinuousAt (fun t => ∫ z, operatorTrace (posteriorCovariance μ t z) ∂outputLaw μ t) u := by
  have hc := T2IntegralContinuity.integrable_and_continuousAt_integral_of_locally_bdd_integral_sq
    (μ := μ.prod (stdGaussian E)) (t₀ := u)
    (f := fun t p => ‖posteriorNoiseField μ t p.1 p.2‖^2)
    (fun t => (integrable_noiseField_norm_pow μ t 2).aestronglyMeasurable)
    (show ∃ B : ℝ, ∀ᶠ t in nhds u,
      Integrable (fun p : E × E => (‖posteriorNoiseField μ t p.1 p.2‖^2)^2) (μ.prod (stdGaussian E)) ∧
      (∫ p : E × E, (‖posteriorNoiseField μ t p.1 p.2‖^2)^2 ∂μ.prod (stdGaussian E)) ≤ B from ?_)
    (Filter.Eventually.of_forall (fun p => (hasDerivAt_posteriorNoiseField_norm_sq_time μ u p.1 p.2).continuousAt))
  · simpa only [integral_noise_norm_sq_eq_trace] using hc.2
  · refine ⟨2^5 * ∫ g : E, ‖g‖^4 ∂stdGaussian E, Filter.Eventually.of_forall ?_⟩
    intro t
    constructor
    · simpa only [← pow_mul, posteriorNoiseField, posteriorFluctuation] using integrable_noiseField_norm_pow μ t 4
    · simp only [← pow_mul]
      change (∫ p : E × E, ‖posteriorFluctuation μ t (Real.exp t • p.1+p.2) p.1‖^4 ∂μ.prod (stdGaussian E)) ≤ _
      rw [integral_noise_fluctuation_moment]
      exact integral_fluctuation_moment_le_gaussian μ t 4
end SqrtDiffusion.Channel
