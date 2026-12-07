import SqrtDiffusion.Channel.MomentDomination

/-! Integrability of posterior trajectory-score energy, established without the
averaged Gaussian divergence isometry. The conditional fourth residual moment
dominates J with a coarse constant 10. Only a probability prior is required. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma posteriorTimeScore_eq_noise_inner (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z x : E) :
    posteriorTimeScore μ u z x =
      inner ℝ (z - Real.exp u • x) (posteriorFluctuation μ u z x) +
        operatorTrace (posteriorCovariance μ u z) := by
  unfold posteriorTimeScore
  have h : z - posteriorMean μ u z = (z - Real.exp u • x) + posteriorFluctuation μ u z x := by
    unfold posteriorFluctuation
    abel
  rw [h, inner_add_left, real_inner_self_eq_norm_sq]
  ring

lemma norm_posteriorFluctuation_sq_le (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z x : E) :
    ‖posteriorFluctuation μ u z x‖^2 ≤
      2 * ‖z - posteriorMean μ u z‖^2 + 2 * ‖z - Real.exp u • x‖^2 := by
  have h : posteriorFluctuation μ u z x = (z - posteriorMean μ u z) - (z - Real.exp u • x) := by
    unfold posteriorFluctuation
    abel
  rw [h]
  have hn := norm_sub_le (z - posteriorMean μ u z) (z - Real.exp u • x)
  nlinarith [sq_nonneg (‖z - posteriorMean μ u z‖ - ‖z - Real.exp u • x‖),
    norm_nonneg ((z - posteriorMean μ u z) - (z - Real.exp u • x)),
    norm_nonneg (z - posteriorMean μ u z), norm_nonneg (z - Real.exp u • x)]

lemma posteriorTimeScore_sq_le (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z x : E) :
    posteriorTimeScore μ u z x ^ 2 ≤
      4 * ‖z - Real.exp u • x‖^4 +
      4 * ‖z - posteriorMean μ u z‖^2 * ‖z - Real.exp u • x‖^2 +
      2 * operatorTrace (posteriorCovariance μ u z)^2 := by
  rw [posteriorTimeScore_eq_noise_inner]
  have hi := abs_real_inner_le_norm (z - Real.exp u • x) (posteriorFluctuation μ u z x)
  have hu := norm_posteriorFluctuation_sq_le μ u z x
  have hi2 : inner ℝ (z - Real.exp u • x) (posteriorFluctuation μ u z x)^2 ≤
      ‖z - Real.exp u • x‖^2 * ‖posteriorFluctuation μ u z x‖^2 := by
    nlinarith [sq_abs (inner ℝ (z - Real.exp u • x) (posteriorFluctuation μ u z x)),
      abs_nonneg (inner ℝ (z - Real.exp u • x) (posteriorFluctuation μ u z x)),
      mul_nonneg (norm_nonneg (z - Real.exp u • x)) (norm_nonneg (posteriorFluctuation μ u z x))]
  have hp := mul_le_mul_of_nonneg_left hu (sq_nonneg ‖z - Real.exp u • x‖)
  nlinarith [sq_nonneg (inner ℝ (z - Real.exp u • x) (posteriorFluctuation μ u z x) -
    operatorTrace (posteriorCovariance μ u z))]

lemma integrable_posterior_noise_pow (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) (n : ℕ) :
    Integrable (fun x => ‖z - Real.exp u • x‖^n) (posterior μ u z) := by
  have h := (memLp_const z).sub ((memLp_posterior_nat μ u z n).const_smul (Real.exp u))
  change MemLp (fun x : E => z - Real.exp u • x) n (posterior μ u z) at h
  exact h.integrable_norm_pow'

lemma noise_moment_two_sq_le_four (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    (∫ x, ‖z - Real.exp u • x‖^2 ∂posterior μ u z)^2 ≤
      ∫ x, ‖z - Real.exp u • x‖^4 ∂posterior μ u z := by
  have hs : MemLp (fun x => ‖z - Real.exp u • x‖^2) 2 (posterior μ u z) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa only [← pow_mul] using integrable_posterior_noise_pow μ u z 4
  simpa only [← pow_mul] using sq_integral_le_integral_sq _ hs

lemma posteriorFisherInformation_le_noise_fourth (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    posteriorFisherInformation μ u z ≤ 10 * ∫ x, ‖z - Real.exp u • x‖^4 ∂posterior μ u z := by
  have h4 := integrable_posterior_noise_pow μ u z 4
  have h2 := integrable_posterior_noise_pow μ u z 2
  have hc : Integrable (fun x => 4 * ‖z - posteriorMean μ u z‖^2 * ‖z - Real.exp u • x‖^2)
      (posterior μ u z) := h2.const_mul _
  have hd : Integrable (fun x => 4 * ‖z - Real.exp u • x‖^4 +
      4 * ‖z - posteriorMean μ u z‖^2 * ‖z - Real.exp u • x‖^2) (posterior μ u z) := (h4.const_mul 4).add hc
  have hb : Integrable (fun x => 4 * ‖z - Real.exp u • x‖^4 +
      4 * ‖z - posteriorMean μ u z‖^2 * ‖z - Real.exp u • x‖^2 +
      2 * operatorTrace (posteriorCovariance μ u z)^2) (posterior μ u z) :=
    ((h4.const_mul 4).add hc).add (integrable_const _)
  have h := integral_mono (integrable_posteriorTimeScore_sq μ u z) hb (posteriorTimeScore_sq_le μ u z)
  rw [integral_add hd (integrable_const _),
    integral_add (h4.const_mul 4) hc, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  have ht := trace_posteriorCovariance_sq_le_noise_fourth μ u z
  have hn := noise_moment_two_sq_le_four μ u z
  have hr : ‖z - posteriorMean μ u z‖^2 ≤ ∫ x, ‖z - Real.exp u • x‖^2 ∂posterior μ u z := by
    rw [integral_posterior_noise_sq]
    exact le_add_of_nonneg_left (trace_posteriorCovariance_nonneg μ u z)
  have hp := mul_le_mul_of_nonneg_right hr
    (integral_nonneg (fun x : E => sq_nonneg ‖z - Real.exp u • x‖) :
      0 ≤ ∫ x, ‖z - Real.exp u • x‖^2 ∂posterior μ u z)
  unfold posteriorFisherInformation
  nlinarith

lemma integrable_posteriorFisherInformation (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (posteriorFisherInformation μ u) (outputLaw μ u) := by
  have hm := (measurable_posteriorFisherInformation μ).comp ((measurable_const (a := u)).prodMk (measurable_id (α := E)))
  change Measurable (posteriorFisherInformation μ u) at hm
  apply ((integrable_posterior_noise_moment μ u 4).const_mul 10).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (posteriorFisherInformation_nonneg μ u z)]
  exact posteriorFisherInformation_le_noise_fourth μ u z

lemma integral_posteriorFisherInformation_le_gaussian_fourth (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) :
    (∫ z, posteriorFisherInformation μ u z ∂outputLaw μ u) ≤
      10 * ∫ g : E, ‖g‖^4 ∂stdGaussian E := by
  have h := integral_mono (integrable_posteriorFisherInformation μ u)
    ((integrable_posterior_noise_moment μ u 4).const_mul 10)
    (posteriorFisherInformation_le_noise_fourth μ u)
  simpa only [integral_const_mul, integral_posterior_noise_moment] using h

end SqrtDiffusion.Channel
