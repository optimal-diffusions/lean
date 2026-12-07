import SqrtDiffusion.Channel.CompactTestGaussian

/-! # Compact-test Stein identity for the actual channel law

The literal Gaussian product correction is averaged over the prior and then
identified with the genuine posterior mean. No regularity or moment of the prior
is needed for this correction alone.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {f : EuclideanSpace ℝ ι → ℝ}

omit [IsProbabilityMeasure prior] in
 theorem integral_compactTestLaplacian_output_eq_product (hf : ContDiff ℝ 2 f) (u : ℝ) :
    (∫ z, compactTestLaplacian f z ∂outputLaw prior u) =
      ∫ p : E × E, compactTestLaplacian f (Real.exp u • p.1+p.2)
        ∂prior.prod (stdGaussian E) := by
  change (∫ z, compactTestLaplacian f z
    ∂(prior.prod (stdGaussian E)).map (fun p => Real.exp u • p.1+p.2)) = _
  exact integral_map (by fun_prop) (continuous_compactTestLaplacian hf).measurable.aestronglyMeasurable

 theorem integral_compactTest_noise_eq_laplacian_product (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (u : ℝ) :
    (∫ p : E × E, fderiv ℝ f (Real.exp u • p.1+p.2) p.2 ∂prior.prod (stdGaussian E)) =
      ∫ p : E × E, compactTestLaplacian f (Real.exp u • p.1+p.2)
        ∂prior.prod (stdGaussian E) := by
  rw [integral_prod _ (integrable_compactTest_noise_product prior hf hc u),
    integral_prod _ (integrable_compactTestLaplacian_comp hf hc (by fun_prop))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    compactTest_gaussian_correction hf hc (Real.exp u • x))

 theorem channel_compactTest_stein (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (u : ℝ) :
    (∫ z, fderiv ℝ f z (z-posteriorMean prior u z) ∂outputLaw prior u) =
      ∫ z, compactTestLaplacian f z ∂outputLaw prior u := by
  rw [integral_compactTest_residual_eq_noise_product prior hf hc,
    integral_compactTestLaplacian_output_eq_product prior hf]
  exact integral_compactTest_noise_eq_laplacian_product prior hf hc u

 theorem channel_compactTest_stein_correction (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (u : ℝ) :
    (∫ z, fderiv ℝ f z (posteriorMean prior u z-z)+compactTestLaplacian f z
      ∂outputLaw prior u) = 0 := by
  have hi := integrable_compactTest_residual_pair prior hf hc u
  have heq : (fun z => fderiv ℝ f z (posteriorMean prior u z-z)) =
      (fun z => -fderiv ℝ f z (z-posteriorMean prior u z)) := by
    funext z
    rw [show posteriorMean prior u z-z = -(z-posteriorMean prior u z) by abel,map_neg]
  have hn : Integrable (fun z => fderiv ℝ f z (posteriorMean prior u z-z))
      (outputLaw prior u) := by rw [heq]; exact hi.neg
  have hl : Integrable (compactTestLaplacian f) (outputLaw prior u) := by
    simpa only [id_eq] using integrable_compactTestLaplacian_comp hf hc
      (μ := outputLaw prior u) measurable_id
  rw [integral_add hn hl,heq,integral_neg,channel_compactTest_stein prior hf hc u]
  ring

end SqrtDiffusion.Channel
