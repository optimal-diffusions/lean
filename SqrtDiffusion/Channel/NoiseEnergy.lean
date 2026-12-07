import SqrtDiffusion.Channel.NoiseField
import SqrtDiffusion.Channel.GaussianIsometryLp
import SqrtDiffusion.Channel.OperatorMomentBounds
/-! Actual posterior noise-field second derivative, Gaussian Lp bounds for
almost every original datum, and its conditional Gaussian energy identity. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def posteriorNoiseSecondDerivative (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (x g : E) : E →L[ℝ] E →L[ℝ] E :=
  -fderiv ℝ (posteriorCovariance μ u) (Real.exp u • x+g)
lemma hasFDerivAt_posteriorNoiseJacobian (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (x g : E) :
    HasFDerivAt (posteriorNoiseJacobian μ u x) (posteriorNoiseSecondDerivative μ u x g) g := by
  have h := ((differentiableAt_posteriorCovariance μ hμ u (Real.exp u • x+g)).hasFDerivAt.comp g
    ((hasFDerivAt_id g).const_add (Real.exp u • x))).neg
  convert h using 1
  · rfl
  · simp only [posteriorNoiseSecondDerivative, ContinuousLinearMap.comp_id]
lemma memLp_nat_of_integrable_norm_pow {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] {ν : Measure Ω} {f : Ω → F} (n : ℕ) (hn : n ≠ 0)
    (hm : AEStronglyMeasurable f ν) (hi : Integrable (fun x => ‖f x‖^n) ν) : MemLp f n ν := by
  rw [← integrable_norm_rpow_iff hm (by exact_mod_cast hn) (by simp)]
  simpa using hi

lemma ae_memLp_posteriorNoise_derivatives (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) : ∀ᵐ x ∂μ,
      MemLp (posteriorNoiseField μ u x) 8 (stdGaussian E) ∧
      MemLp (posteriorNoiseJacobian μ u x) 8 (stdGaussian E) ∧
      MemLp (posteriorNoiseSecondDerivative μ u x) 4 (stdGaussian E) := by
  filter_upwards [ae_integrable_noiseField_norm_pow μ u, ae_integrable_noiseCovariance_norm_pow μ u,
    ae_integrable_noiseCovariance_derivative_norm_pow μ hμ u] with x hU hC hD
  have hmU : Continuous (posteriorNoiseField μ u x) :=
    Differentiable.continuous (fun g => (hasFDerivAt_posteriorNoiseField μ hμ u x g).differentiableAt)
  have hmC : Continuous (posteriorNoiseJacobian μ u x) :=
    Differentiable.continuous (fun g => differentiableAt_posteriorNoiseJacobian μ hμ u x g)
  have hmD : Measurable (posteriorNoiseSecondDerivative μ u x) :=
    ((measurable_fderiv ℝ (posteriorCovariance μ u)).comp (by fun_prop)).neg
  constructor
  · apply memLp_nat_of_integrable_norm_pow 8 (by norm_num) hmU.aestronglyMeasurable
    exact hU 8
  constructor
  · apply memLp_nat_of_integrable_norm_pow 8 (by norm_num) hmC.aestronglyMeasurable
    simpa only [posteriorNoiseJacobian, norm_neg] using hC 8
  · have hn : MemLp (fun g => ‖posteriorNoiseSecondDerivative μ u x g‖) 4 (stdGaussian E) := by
      apply memLp_nat_of_integrable_norm_pow 4 (by norm_num) hmD.norm.aestronglyMeasurable
      simpa only [posteriorNoiseSecondDerivative, ContinuousLinearMap.opNorm_neg, norm_norm] using hD 4
    have he := hn.enorm
    rw [memLp_iff] at he ⊢
    convert he using 1
    apply eLpNorm_congr_enorm_ae hmD.aestronglyMeasurable hn.enorm.aestronglyMeasurable
    filter_upwards [] with g
    simp only [enorm_eq_self, enorm_eq_nnnorm]
    apply congrArg (fun r : NNReal => (r : ENNReal))
    apply Subtype.ext
    change ‖posteriorNoiseSecondDerivative μ u x g‖ = |‖posteriorNoiseSecondDerivative μ u x g‖|
    exact (abs_of_nonneg (norm_nonneg (posteriorNoiseSecondDerivative μ u x g))).symm
lemma ae_posterior_noise_energy_identity (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) : ∀ᵐ x ∂μ,
      (∫ g : E, posteriorTimeScore μ u (Real.exp u • x+g) x ^ 2 ∂stdGaussian E) =
        (∫ g : E, ‖posteriorFluctuation μ u (Real.exp u • x+g) x‖^2 ∂stdGaussian E) +
        ∫ g : E, covarianceEnergy μ u (Real.exp u • x+g) ∂stdGaussian E := by
  classical
  filter_upwards [ae_memLp_posteriorNoise_derivatives μ hμ u] with x hx
  have h := stdGaussian_divergence_isometry_of_memLp
    (fun g => hasFDerivAt_posteriorNoiseField μ hμ u x g)
    (fun g => hasFDerivAt_posteriorNoiseJacobian μ hμ u x g) hx.1 hx.2.1 hx.2.2
  simpa only [gaussianDivergence_posteriorNoiseField, posteriorNoiseJacobian_energy,
    posteriorNoiseField, posteriorFluctuation] using h
end SqrtDiffusion.Channel
