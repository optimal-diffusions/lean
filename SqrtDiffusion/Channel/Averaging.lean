import Mathlib.Probability.Distributions.Gaussian.Fernique
import SqrtDiffusion.Channel.TimeScore
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Averaging normalized Gaussian posteriors

The posterior is on the fixed original data variable. Disintegration transfers
posterior averages to the actual observation-first joint law. In particular,
the residual observation minus scaled signal has exactly standard Gaussian
moments. These statements require only a probability prior, not prior moments.
They establish finiteness and the ambient-dimension bound for the averaged
centered covariance trace, but do not assert the MMSE derivative or intrinsic
covering-number bounds.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma measurable_posterior_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure E) [IsProbabilityMeasure μ] {f : (ℝ × E) × E → F} (hf : Measurable f) :
    Measurable (fun p : ℝ × E => ∫ x, f (p,x) ∂posterior μ p.1 p.2) := by
  have h := hf.stronglyMeasurable.integral_kernel_prod_right' (κ := posteriorKernel μ)
  convert h.measurable using 1
  funext p
  rcases p with ⟨u,z⟩
  rfl

lemma measurable_posteriorMean (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ × E => posteriorMean μ p.1 p.2) := by
  simp_rw [posteriorMean_eq_integral]
  exact measurable_posterior_integral μ (f := fun p : (ℝ × E) × E => Real.exp p.1.1 • p.2) (by fun_prop)

lemma lintegral_posterior (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ)
    {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, ∫⁻ x, f (z,x) ∂posterior μ u z ∂outputLaw μ u =
      ∫⁻ p, f (Real.exp u • p.1 + p.2, p.1) ∂μ.prod (stdGaussian E) := by
  rw [← Measure.lintegral_compProd hf, posterior_disintegration, jointLaw_eq_map]
  exact lintegral_map hf (by fun_prop)

lemma integral_posterior (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × E → F} (hf : AEStronglyMeasurable f (jointLaw μ u))
    (hfi : Integrable f (jointLaw μ u)) :
    ∫ z, ∫ x, f (z,x) ∂posterior μ u z ∂outputLaw μ u =
      ∫ p, f (Real.exp u • p.1 + p.2, p.1) ∂μ.prod (stdGaussian E) := by
  rw [← posterior_disintegration] at hfi
  rw [← Measure.integral_compProd hfi, posterior_disintegration, jointLaw_eq_map]
  rw [jointLaw_eq_map] at hf
  exact integral_map (by fun_prop) hf

lemma measurable_posteriorFluctuation (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : (ℝ × E) × E => posteriorFluctuation μ p.1.1 p.1.2 p.2) := by
  unfold posteriorFluctuation
  exact (by fun_prop : Measurable (fun p : (ℝ × E) × E => Real.exp p.1.1 • p.2)).sub
    ((measurable_posteriorMean μ).comp measurable_fst)

lemma measurable_trace_posteriorCovariance (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ × E => operatorTrace (posteriorCovariance μ p.1 p.2)) := by
  simp_rw [← integral_posteriorFluctuation_norm_sq]
  exact measurable_posterior_integral μ ((measurable_posteriorFluctuation μ).norm.pow_const 2)

lemma measurable_posteriorTimeScore (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : (ℝ × E) × E => posteriorTimeScore μ p.1.1 p.1.2 p.2) := by
  unfold posteriorTimeScore
  exact (measurable_snd.comp measurable_fst |>.sub ((measurable_posteriorMean μ).comp measurable_fst)).inner
    (measurable_posteriorFluctuation μ) |>.sub
      (((measurable_posteriorFluctuation μ).norm.pow_const 2).sub
        ((measurable_trace_posteriorCovariance μ).comp measurable_fst))

lemma measurable_posteriorFisherInformation (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ × E => posteriorFisherInformation μ p.1 p.2) := by
  exact measurable_posterior_integral μ ((measurable_posteriorTimeScore μ).pow_const 2)

lemma lintegral_posterior_noise (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, ∫⁻ x, f (z - Real.exp u • x) ∂posterior μ u z ∂outputLaw μ u =
      ∫⁻ g, f g ∂stdGaussian E := by
  rw [lintegral_posterior μ u (f := fun p : E × E => f (p.1 - Real.exp u • p.2)) (hf.comp (by fun_prop))]
  simp only [add_sub_cancel_left]
  have hm : Measurable (fun p : E × E => f p.2) := hf.comp measurable_snd
  rw [lintegral_prod _ hm.aemeasurable]
  simp

lemma integrable_joint_noise (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ)
    {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : StronglyMeasurable f) (hfi : Integrable f (stdGaussian E)) :
    Integrable (fun p : E × E => f (p.1 - Real.exp u • p.2)) (jointLaw μ u) := by
  rw [jointLaw_eq_map]
  have hm : AEStronglyMeasurable (fun p : E × E => f (p.1 - Real.exp u • p.2))
      ((μ.prod (stdGaussian E)).map (fun p => (Real.exp u • p.1 + p.2,p.1))) :=
    (hf.comp_measurable (by fun_prop)).aestronglyMeasurable
  rw [integrable_map_measure hm (by fun_prop)]
  simpa only [Function.comp_def, add_sub_cancel_left] using hfi.comp_snd μ

lemma integral_posterior_noise (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    (hf : StronglyMeasurable f) (hfi : Integrable f (stdGaussian E)) :
    ∫ z, ∫ x, f (z - Real.exp u • x) ∂posterior μ u z ∂outputLaw μ u =
      ∫ g, f g ∂stdGaussian E := by
  rw [integral_posterior μ u (f := fun p : E × E => f (p.1 - Real.exp u • p.2))
    (hf.comp_measurable (by fun_prop)).aestronglyMeasurable (integrable_joint_noise μ u hf hfi)]
  simp only [add_sub_cancel_left]
  rw [integral_prod _ (hfi.comp_snd μ)]
  simp

lemma integral_posterior_noise_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    (∫ x, ‖z - Real.exp u • x‖ ^ 2 ∂posterior μ u z) =
      operatorTrace (posteriorCovariance μ u z) + ‖z - posteriorMean μ u z‖ ^ 2 := by
  have hY := (memLp_posterior_nat μ u z 2).const_smul (Real.exp u)
  change MemLp (fun x : E => Real.exp u • x) 2 (posterior μ u z) at hY
  have hi := hY.integrable (by norm_num)
  have hsq := hY.integrable_norm_pow'
  have hc : Integrable (fun x : E => 2 * inner ℝ z (Real.exp u • x)) (posterior μ u z) := (hi.const_inner z).const_mul 2
  have htrace := trace_centered_covariance (signalPosterior μ u z) (memLp_signalPosterior_nat μ u z 2)
  change operatorTrace (posteriorCovariance μ u z) = _ at htrace
  rw [signalPosterior, integral_map (by fun_prop) (by fun_prop)] at htrace
  change operatorTrace (posteriorCovariance μ u z) =
    (∫ x, ‖Real.exp u • x‖^2 ∂posterior μ u z) - ‖posteriorMean μ u z‖^2 at htrace
  simp_rw [norm_sub_sq_real]
  have hd : Integrable (fun x : E => ‖z‖^2 - 2 * inner ℝ z (Real.exp u • x)) (posterior μ u z) := (integrable_const _).sub hc
  rw [integral_add hd hsq,
    integral_sub (integrable_const _) hc, integral_const_mul, integral_inner hi,
    ← posteriorMean_eq_integral, integral_const, probReal_univ, one_smul, htrace]
  ring

lemma integrable_posterior_noise_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    Integrable (fun z => ∫ x, ‖z - Real.exp u • x‖ ^ n ∂posterior μ u z) (outputLaw μ u) := by
  have hg : Integrable (fun g : E => ‖g‖ ^ n) (stdGaussian E) :=
    (IsGaussian.memLp_id (stdGaussian E) n (by simp)).integrable_norm_pow'
  have hj := integrable_joint_noise μ u (by fun_prop) hg
  rw [← posterior_disintegration] at hj
  have hi := (Measure.integrable_compProd_iff hj.aestronglyMeasurable).mp hj |>.2
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hi

lemma integral_posterior_noise_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (n : ℕ) :
    (∫ z, ∫ x, ‖z - Real.exp u • x‖ ^ n ∂posterior μ u z ∂outputLaw μ u) =
      ∫ g : E, ‖g‖ ^ n ∂stdGaussian E := by
  exact integral_posterior_noise μ u (by fun_prop)
    (IsGaussian.memLp_id (stdGaussian E) n (by simp)).integrable_norm_pow'

lemma trace_posteriorCovariance_nonneg (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : 0 ≤ operatorTrace (posteriorCovariance μ u z) := by
  rw [← integral_posteriorFluctuation_norm_sq]
  exact integral_nonneg fun _ => sq_nonneg _

lemma trace_posteriorCovariance_le_noise_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    operatorTrace (posteriorCovariance μ u z) ≤
      ∫ x, ‖z - Real.exp u • x‖^2 ∂posterior μ u z := by
  rw [integral_posterior_noise_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma integrable_trace_posteriorCovariance (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (fun z => operatorTrace (posteriorCovariance μ u z)) (outputLaw μ u) := by
  apply (integrable_posterior_noise_moment μ u 2).mono'
    (((measurable_trace_posteriorCovariance μ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  filter_upwards [] with z
  change ‖operatorTrace (posteriorCovariance μ u z)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (trace_posteriorCovariance_nonneg μ u z)]
  exact trace_posteriorCovariance_le_noise_sq μ u z

lemma integral_trace_posteriorCovariance_le_gaussian (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) :
    (∫ z, operatorTrace (posteriorCovariance μ u z) ∂outputLaw μ u) ≤
      ∫ g : E, ‖g‖^2 ∂stdGaussian E := by
  rw [← integral_posterior_noise_moment μ u 2]
  exact integral_mono (integrable_trace_posteriorCovariance μ u)
    (integrable_posterior_noise_moment μ u 2) (trace_posteriorCovariance_le_noise_sq μ u)

lemma integral_norm_sq_stdGaussian :
    (∫ g : E, ‖g‖ ^ 2 ∂stdGaussian E) = Fintype.card ι := by
  have h := trace_centered_covariance (stdGaussian E) IsGaussian.memLp_two_id
  rw [integral_id_stdGaussian, norm_zero, zero_pow (by norm_num), sub_zero,
    covarianceBilin_stdGaussian] at h
  rw [← h]
  have hid : InnerProductSpace.continuousLinearMapOfBilin (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) =
      ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    simp [InnerProductSpace.continuousLinearMapOfBilin_apply]
  rw [hid]
  simp [operatorTrace]

/-- Probability-only MMSE bound in normalized coordinates. -/
lemma integral_trace_posteriorCovariance_le_dimension (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) :
    (∫ z, operatorTrace (posteriorCovariance μ u z) ∂outputLaw μ u) ≤ Fintype.card ι := by
  simpa only [integral_norm_sq_stdGaussian] using integral_trace_posteriorCovariance_le_gaussian μ u

end SqrtDiffusion.Channel
