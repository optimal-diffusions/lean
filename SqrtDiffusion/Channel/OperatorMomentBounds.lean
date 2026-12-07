import SqrtDiffusion.Channel.CenteredMomentBounds
import SqrtDiffusion.Channel.CovarianceThirdMoment
import Mathlib.Analysis.Calculus.FDeriv.Measurable
/-! All-order covariance and covariance-derivative moments, and their almost-every
original-datum Gaussian sections. These discharge moment prerequisites without
asserting a Gaussian energy identity. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integrable_posteriorCovariance_norm_pow (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    Integrable (fun z => ‖posteriorCovariance μ u z‖^n) (outputLaw μ u) := by
  have hm := ((measurable_posteriorCovariance μ).comp
    ((measurable_const (a := u)).prodMk measurable_id)).norm.pow_const n
  apply (integrable_fluctuation_moment_power μ u 2 n).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  change ‖‖posteriorCovariance μ u z‖^n‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [integral_posteriorFluctuation_norm_sq]
  exact norm_posteriorCovariance_le_trace μ u z

lemma integrable_posteriorCovariance_derivative_norm_pow (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (n : ℕ) :
    Integrable (fun z => ‖fderiv ℝ (posteriorCovariance μ u) z‖^n) (outputLaw μ u) := by
  have hm := (measurable_fderiv ℝ (posteriorCovariance μ u)).norm.pow_const n
  apply (integrable_fluctuation_moment_power μ u 3 n).mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_posteriorCovariance_le_third_moment μ hμ u z) n
lemma integrable_joint_output_function {F : Type*} [NormedAddCommGroup F]
    (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {f : E → F}
    (hf : StronglyMeasurable f) (hi : Integrable f (outputLaw μ u)) :
    Integrable (fun p : E × E => f p.1) (jointLaw μ u) := by
  rw [← posterior_disintegration]
  apply (Measure.integrable_compProd_iff (hf.comp_measurable measurable_fst).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun z => integrable_const (f z))
  · simpa using hi.norm

lemma integrable_signal_noise_iff {F : Type*} [NormedAddCommGroup F]
    (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {f : E × E → F}
    (hf : StronglyMeasurable f) :
    Integrable f (jointLaw μ u) ↔
      Integrable (fun p : E × E => f (Real.exp u • p.1+p.2,p.1)) (μ.prod (stdGaussian E)) := by
  rw [jointLaw_eq_map]
  exact integrable_map_measure hf.aestronglyMeasurable (by fun_prop)

lemma integrable_noiseField_norm_pow (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    Integrable (fun p : E × E => ‖posteriorFluctuation μ u (Real.exp u • p.1+p.2) p.1‖^n)
      (μ.prod (stdGaussian E)) := by
  apply (integrable_signal_noise_iff μ u (f := fun p => ‖posteriorFluctuation μ u p.1 p.2‖^n) ?_).mp
    (integrable_joint_fluctuation_moment μ u n)
  exact (((measurable_posteriorFluctuation μ).comp
    (((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd)).norm.pow_const n).stronglyMeasurable
lemma integrable_output_function_signal_noise {F : Type*} [NormedAddCommGroup F]
    (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {f : E → F}
    (hf : StronglyMeasurable f) (hi : Integrable f (outputLaw μ u)) :
    Integrable (fun p : E × E => f (Real.exp u • p.1+p.2)) (μ.prod (stdGaussian E)) :=
  (integrable_signal_noise_iff μ u (hf.comp_measurable measurable_fst)).mp
    (integrable_joint_output_function μ u hf hi)

lemma ae_integrable_noiseField_norm_pow (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : ∀ᵐ x ∂μ, ∀ n : ℕ,
      Integrable (fun g : E => ‖posteriorFluctuation μ u (Real.exp u • x+g) x‖^n) (stdGaussian E) := by
  rw [ae_all_iff]
  intro n
  exact (integrable_prod_iff (integrable_noiseField_norm_pow μ u n).aestronglyMeasurable).mp
    (integrable_noiseField_norm_pow μ u n) |>.1

lemma ae_integrable_noiseCovariance_norm_pow (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : ∀ᵐ x ∂μ, ∀ n : ℕ,
      Integrable (fun g : E => ‖posteriorCovariance μ u (Real.exp u • x+g)‖^n) (stdGaussian E) := by
  rw [ae_all_iff]
  intro n
  have hm := ((measurable_posteriorCovariance μ).comp
    ((measurable_const (a := u)).prodMk measurable_id)).norm.pow_const n
  have hi := integrable_output_function_signal_noise μ u hm.stronglyMeasurable
    (integrable_posteriorCovariance_norm_pow μ u n)
  exact (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1

lemma ae_integrable_noiseCovariance_derivative_norm_pow (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) : ∀ᵐ x ∂μ, ∀ n : ℕ,
      Integrable (fun g : E => ‖fderiv ℝ (posteriorCovariance μ u) (Real.exp u • x+g)‖^n) (stdGaussian E) := by
  rw [ae_all_iff]
  intro n
  have hm := (measurable_fderiv ℝ (posteriorCovariance μ u)).norm.pow_const n
  have hi := integrable_output_function_signal_noise μ u hm.stronglyMeasurable
    (integrable_posteriorCovariance_derivative_norm_pow μ hμ u n)
  exact (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1
end SqrtDiffusion.Channel
