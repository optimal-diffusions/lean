import SqrtDiffusion.Channel.CompactTestIntegrability

/-! # Posterior averaging of the actual compact-test derivative

These identities use the normalized posterior and the literal signal/noise joint
law. Integrability is derived; no conditional-law or interchange callback occurs.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {f : EuclideanSpace ℝ ι → ℝ}

 theorem compactTest_posterior_signal (f : E → ℝ) (u : ℝ) (z : E) :
    (∫ x, fderiv ℝ f z (Real.exp u • x) ∂posterior prior u z) =
      fderiv ℝ f z (posteriorMean prior u z) := by
  rw [posteriorMean_eq_integral]
  exact (fderiv ℝ f z).integral_comp_comm
    (((memLp_posterior_nat prior u z 2).integrable (by norm_num)).smul (Real.exp u))

 theorem compactTest_posterior_residual (f : E → ℝ) (u : ℝ) (z : E) :
    (∫ x, fderiv ℝ f z (z-Real.exp u • x) ∂posterior prior u z) =
      fderiv ℝ f z (z-posteriorMean prior u z) := by
  have hi := (fderiv ℝ f z).integrable_comp
    (((memLp_posterior_nat prior u z 2).integrable (by norm_num)).smul (Real.exp u))
  change Integrable (fun x => fderiv ℝ f z (Real.exp u • x)) (posterior prior u z) at hi
  simp_rw [map_sub]
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    compactTest_posterior_signal]

 theorem integrable_compactTest_signal_joint (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) (u : ℝ) :
    Integrable (fun p : E × E => fderiv ℝ f p.1 (Real.exp u • p.2)) (jointLaw prior u) := by
  have hd := continuous_compactTest_fderiv hf
  have hcont : Continuous (fun p : E × E => fderiv ℝ f p.1 (Real.exp u • p.2)) := by fun_prop
  apply (integrable_signal_noise_iff prior u hcont.stronglyMeasurable).mpr
  exact integrable_compactTest_signal_product prior hf hc hμ u

 theorem integrable_compactTest_mean_pair (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) (u : ℝ) :
    Integrable (fun z => fderiv ℝ f z (posteriorMean prior u z)) (outputLaw prior u) := by
  have hi := integrable_compactTest_signal_joint prior hf hc hμ u
  rw [← posterior_disintegration] at hi
  simpa only [Kernel.prodMkLeft_apply,Kernel.const_apply,compactTest_posterior_signal] using hi.integral_compProd

 theorem integral_compactTest_mean_eq_signal_product (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) (u : ℝ) :
    (∫ z, fderiv ℝ f z (posteriorMean prior u z) ∂outputLaw prior u) =
      ∫ p : E × E, fderiv ℝ f (Real.exp u • p.1+p.2) (Real.exp u • p.1)
        ∂prior.prod (stdGaussian E) := by
  have hi := integrable_compactTest_signal_joint prior hf hc hμ u
  have h := integral_posterior prior u hi.aestronglyMeasurable hi
  simpa only [compactTest_posterior_signal] using h

 theorem integrable_compactTest_residual_joint (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (u : ℝ) :
    Integrable (fun p : E × E => fderiv ℝ f p.1 (p.1-Real.exp u • p.2))
      (jointLaw prior u) := by
  have hd := continuous_compactTest_fderiv hf
  have hcont : Continuous (fun p : E × E => fderiv ℝ f p.1 (p.1-Real.exp u • p.2)) := by fun_prop
  apply (integrable_signal_noise_iff prior u hcont.stronglyMeasurable).mpr
  simpa only [add_sub_cancel_left] using integrable_compactTest_noise_product prior hf hc u

 theorem integrable_compactTest_residual_pair (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (u : ℝ) :
    Integrable (fun z => fderiv ℝ f z (z-posteriorMean prior u z)) (outputLaw prior u) := by
  have hi := integrable_compactTest_residual_joint prior hf hc u
  rw [← posterior_disintegration] at hi
  simpa only [Kernel.prodMkLeft_apply,Kernel.const_apply,compactTest_posterior_residual] using hi.integral_compProd

 theorem integral_compactTest_residual_eq_noise_product (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (u : ℝ) :
    (∫ z, fderiv ℝ f z (z-posteriorMean prior u z) ∂outputLaw prior u) =
      ∫ p : E × E, fderiv ℝ f (Real.exp u • p.1+p.2) p.2
        ∂prior.prod (stdGaussian E) := by
  have hi := integrable_compactTest_residual_joint prior hf hc u
  have h := integral_posterior prior u hi.aestronglyMeasurable hi
  simpa only [compactTest_posterior_residual,add_sub_cancel_left] using h

end SqrtDiffusion.Channel
