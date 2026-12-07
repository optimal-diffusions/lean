import SqrtDiffusion.Channel.NoiseEnergy
/-! The manuscript averaged Gaussian posterior energy identity E_q J=C1+C2.
All derivative and integrability hypotheses are derived under finite prior
second moment, allowing singular priors. C2 is the trace of the square of the
centered covariance operator. -/

open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integrable_joint_posteriorTimeScore_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (fun p : E × E => posteriorTimeScore μ u p.1 p.2 ^ 2) (jointLaw μ u) := by
  have hm : Measurable (fun p : E × E => posteriorTimeScore μ u p.1 p.2 ^ 2) :=
    ((measurable_posteriorTimeScore μ).comp
      (((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd)).pow_const 2
  rw [← posterior_disintegration]
  apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun z => integrable_posteriorTimeScore_sq μ u z)
  · have hi := integrable_posteriorFisherInformation μ u
    change Integrable (fun z => ∫ x, posteriorTimeScore μ u z x ^ 2 ∂posterior μ u z) (outputLaw μ u) at hi
    simpa only [Real.norm_eq_abs, abs_sq] using hi

lemma integral_output_function_signal_noise {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {f : E → F}
    (hf : StronglyMeasurable f) (hi : Integrable f (outputLaw μ u)) :
    (∫ z, f z ∂outputLaw μ u) =
      ∫ p : E × E, f (Real.exp u • p.1+p.2) ∂μ.prod (stdGaussian E) := by
  have h := integral_posterior μ u (f := fun p => f p.1)
    (hf.comp_measurable measurable_fst).aestronglyMeasurable (integrable_joint_output_function μ u hf hi)
  simpa using h

lemma integral_posteriorFisherInformation_eq_energy (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    (∫ z, posteriorFisherInformation μ u z ∂outputLaw μ u) =
      (∫ z, operatorTrace (posteriorCovariance μ u z) ∂outputLaw μ u) +
      ∫ z, covarianceEnergy μ u z ∂outputLaw μ u := by
  have hA := integrable_joint_posteriorTimeScore_sq μ u
  have hU := integrable_joint_fluctuation_moment μ u 2
  have hCm := measurable_covarianceEnergy μ u
  have hC := integrable_output_function_signal_noise μ u hCm.stronglyMeasurable
    (integrable_covarianceEnergy μ u)
  have hmA : Measurable (fun p : E × E => posteriorTimeScore μ u p.1 p.2 ^ 2) :=
    ((measurable_posteriorTimeScore μ).comp
      (((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd)).pow_const 2
  have hAp := (integrable_signal_noise_iff μ u hmA.stronglyMeasurable).mp hA
  have hUp := integrable_noiseField_norm_pow μ u 2
  have he := integral_congr_ae (ae_posterior_noise_energy_identity μ hμ u)
  rw [integral_add hUp.integral_prod_left hC.integral_prod_left,
    ← integral_prod _ hAp, ← integral_prod _ hUp, ← integral_prod _ hC] at he
  rw [← integral_posterior μ u hA.aestronglyMeasurable hA,
    ← integral_posterior μ u hU.aestronglyMeasurable hU,
    ← integral_output_function_signal_noise μ u hCm.stronglyMeasurable (integrable_covarianceEnergy μ u)] at he
  simpa only [posteriorFisherInformation, integral_posteriorFluctuation_norm_sq] using he
end SqrtDiffusion.Channel
