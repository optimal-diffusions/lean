import SqrtDiffusion.Channel.CenteredTimeDerivative
import SqrtDiffusion.Channel.OperatorMomentBounds
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma fluctuation_moment_power_le (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n k : ℕ) :
    (∫ x, ‖posteriorFluctuation μ u z x‖^n ∂posterior μ u z)^k ≤
      ∫ x, ‖posteriorFluctuation μ u z x‖^(n*k) ∂posterior μ u z := by
  have hi := (memLp_posteriorFluctuation μ u z n).integrable_norm_pow'
  have hik : Integrable (fun x => (‖posteriorFluctuation μ u z x‖^n)^k) (posterior μ u z) := by
    simpa only [← pow_mul] using (memLp_posteriorFluctuation μ u z (n*k)).integrable_norm_pow'
  simpa only [← pow_mul] using (convexOn_pow k).map_integral_le (by fun_prop) isClosed_Ici
    (Filter.Eventually.of_forall (fun x => pow_nonneg (norm_nonneg (posteriorFluctuation μ u z x)) n)) hi hik

lemma covariance_norm_pow_le_fluctuation_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n : ℕ) :
    ‖posteriorCovariance μ u z‖^n ≤ ∫ x, ‖posteriorFluctuation μ u z x‖^(2*n) ∂posterior μ u z := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_posteriorCovariance_le_trace μ u z) n).trans
  rw [← integral_posteriorFluctuation_norm_sq]
  exact fluctuation_moment_power_le μ u z 2 n

lemma thirdVector_norm_pow_le_fluctuation_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n : ℕ) :
    ‖posteriorThirdVector μ u z‖^n ≤ ∫ x, ‖posteriorFluctuation μ u z x‖^(3*n) ∂posterior μ u z :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_posteriorThirdVector_le_moment μ u z) n).trans
    (fluctuation_moment_power_le μ u z 3 n)

lemma integral_covariance_norm_pow_le_gaussian (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    (∫ z, ‖posteriorCovariance μ u z‖^n ∂outputLaw μ u) ≤
      2^(2*n+1) * ∫ g : E, ‖g‖^(2*n) ∂stdGaussian E := by
  exact (integral_mono (integrable_posteriorCovariance_norm_pow μ u n)
    (integrable_posterior_fluctuation_moment μ u (2*n))
    (fun z => covariance_norm_pow_le_fluctuation_moment μ u z n)).trans
    (integral_fluctuation_moment_le_gaussian μ u (2*n))

lemma integral_thirdVector_norm_pow_le_gaussian (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    (∫ z, ‖posteriorThirdVector μ u z‖^n ∂outputLaw μ u) ≤
      2^(3*n+1) * ∫ g : E, ‖g‖^(3*n) ∂stdGaussian E := by
  exact (integral_mono (integrable_posteriorThirdVector_norm_pow μ u n)
    (integrable_posterior_fluctuation_moment μ u (3*n))
    (fun z => thirdVector_norm_pow_le_fluctuation_moment μ u z n)).trans
    (integral_fluctuation_moment_le_gaussian μ u (3*n))

lemma integrable_meanResidual_norm_pow (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) : Integrable (fun z => ‖z-posteriorMean μ u z‖^n) (outputLaw μ u) := by
  have hm := (measurable_id.sub ((measurable_posteriorMean μ).comp
    ((measurable_const (a := u)).prodMk measurable_id))).norm.pow_const n
  apply (integrable_posterior_noise_moment μ u n).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  change ‖‖z-posteriorMean μ u z‖^n‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact residual_mean_pow_le_noise_moment μ u z n

lemma integral_meanResidual_norm_pow_le_gaussian (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    (∫ z, ‖z-posteriorMean μ u z‖^n ∂outputLaw μ u) ≤ ∫ g : E, ‖g‖^n ∂stdGaussian E := by
  rw [← integral_posterior_noise_moment μ u n]
  exact integral_mono (integrable_meanResidual_norm_pow μ u n) (integrable_posterior_noise_moment μ u n)
    (fun z => residual_mean_pow_le_noise_moment μ u z n)
end SqrtDiffusion.Channel
