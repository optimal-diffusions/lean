import SqrtDiffusion.Legacy.Channel.CompactTestStein
import SqrtDiffusion.Legacy.Channel.CompactTestDifferentiation
import SqrtDiffusion.Diffusion.ReverseDriftRegularity

/-! # Literal channel generator and exact eta cancellation

The variance-one Gaussian correction combines with the actual reverse drift.
Algebraically the cancellation holds for every real eta. The scheduled diffusion
specialization uses its proved positive eta, with Laplacian coefficient eta.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Diffusion
open Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The source drift term plus one half the noise variance times the actual Hessian trace. -/
def channelGenerator (prior : Measure E) [IsFiniteMeasure prior] (eta u : ℝ)
    (f : E → ℝ) (z : E) : ℝ :=
  fderiv ℝ f z (reverseDrift prior eta u z)+eta*compactTestLaplacian f z

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {f : EuclideanSpace ℝ ι → ℝ}

 theorem channelGenerator_eq_mean_correction (eta u : ℝ) (f : E → ℝ) (z : E) :
    channelGenerator prior eta u f z = fderiv ℝ f z (posteriorMean prior u z) +
      eta*(fderiv ℝ f z (posteriorMean prior u z-z)+compactTestLaplacian f z) := by
  simp only [channelGenerator,reverseDrift,map_sub,map_smul,smul_eq_mul]
  ring

 theorem integrable_compactTest_drift (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hμ : MemLp id 2 prior) (eta u : ℝ) :
    Integrable (fun z => fderiv ℝ f z (reverseDrift prior eta u z)) (outputLaw prior u) := by
  simp only [reverseDrift,map_sub,map_smul,smul_eq_mul]
  exact ((integrable_compactTest_mean_pair prior hf hc hμ u).const_mul (1+eta)).sub
    ((integrable_compactTest_output_pair prior hf hc hμ u).const_mul eta)

 theorem integrable_channelGenerator (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hμ : MemLp id 2 prior) (eta u : ℝ) :
    Integrable (channelGenerator prior eta u f) (outputLaw prior u) := by
  have hl : Integrable (compactTestLaplacian f) (outputLaw prior u) := by
    simpa only [id_eq] using integrable_compactTestLaplacian_comp hf hc
      (μ := outputLaw prior u) measurable_id
  exact (integrable_compactTest_drift prior hf hc hμ eta u).add (hl.const_mul eta)

 theorem integral_channelGenerator_eq_mean (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hμ : MemLp id 2 prior) (eta u : ℝ) :
    (∫ z, channelGenerator prior eta u f z ∂outputLaw prior u) =
      ∫ z, fderiv ℝ f z (posteriorMean prior u z) ∂outputLaw prior u := by
  have hl : Integrable (compactTestLaplacian f) (outputLaw prior u) := by
    simpa only [id_eq] using integrable_compactTestLaplacian_comp hf hc
      (μ := outputLaw prior u) measurable_id
  have hn : Integrable (fun z => fderiv ℝ f z (posteriorMean prior u z-z))
      (outputLaw prior u) := by
    have hh := (integrable_compactTest_mean_pair prior hf hc hμ u).sub
      (integrable_compactTest_output_pair prior hf hc hμ u)
    change Integrable (fun z => fderiv ℝ f z (posteriorMean prior u z)-fderiv ℝ f z z)
      (outputLaw prior u) at hh
    simpa only [map_sub] using hh
  have hcorr : Integrable (fun z => eta*(fderiv ℝ f z (posteriorMean prior u z-z)+
      compactTestLaplacian f z)) (outputLaw prior u) := by
    simpa only [Pi.add_apply] using (hn.add hl).const_mul eta
  simp_rw [channelGenerator_eq_mean_correction]
  rw [integral_add (integrable_compactTest_mean_pair prior hf hc hμ u) hcorr,
    integral_const_mul,channel_compactTest_stein_correction prior hf hc u]
  ring

 theorem hasDerivAt_channelGenerator_expectation (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) (eta u : ℝ) :
    HasDerivAt (fun v => ∫ z, f z ∂outputLaw prior v)
      (∫ z, channelGenerator prior eta u f z ∂outputLaw prior u) u := by
  rw [integral_channelGenerator_eq_mean prior hf hc hμ]
  exact hasDerivAt_channel_compactTest prior hf hc hμ u

 theorem continuous_channelGenerator_expectation (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) (eta : ℝ) :
    Continuous (fun u => ∫ z, channelGenerator prior eta u f z ∂outputLaw prior u) := by
  simpa only [integral_channelGenerator_eq_mean prior hf hc hμ] using
    continuous_channel_compactTest_mean prior hf hc hμ

 theorem continuous_channel_compactTest_expectation (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (hμ : MemLp id 2 prior) :
    Continuous (fun u => ∫ z, f z ∂outputLaw prior u) := by
  exact continuous_iff_continuousAt.mpr fun u =>
    (hasDerivAt_channel_compactTest prior hf hc hμ u).continuousAt

end SqrtDiffusion.Diffusion
