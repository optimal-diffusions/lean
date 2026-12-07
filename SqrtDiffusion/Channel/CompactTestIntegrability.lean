import SqrtDiffusion.Channel.CompactTest
import SqrtDiffusion.Channel.OperatorMomentBounds

/-! # Integrability of actual compact-test signal and noise terms

The auxiliary finite-measure adapters are applied below to the literal fixed
prior/Gaussian product. All signal moments come from the actual prior L² premise.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

 theorem integrable_compactTest_comp [IsFiniteMeasure μ] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {z : Ω → E} (hz : Measurable z) :
    Integrable (fun w => f (z w)) μ := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := compactTest_bounds hf hc
  apply (integrable_const C₀).mono' (hf.continuous.measurable.comp hz).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun w => b₀ (z w)

 theorem integrable_compactTestLaplacian_comp [IsFiniteMeasure μ] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {z : Ω → E} (hz : Measurable z) :
    Integrable (fun w => compactTestLaplacian f (z w)) μ := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := compactTest_bounds hf hc
  apply (integrable_const ((Fintype.card ι : ℝ)*C₂)).mono'
    ((continuous_compactTestLaplacian hf).measurable.comp hz).aestronglyMeasurable
  filter_upwards [] with w
  exact (compactTestLaplacian_norm_le f (z w)).trans
    (mul_le_mul_of_nonneg_left (b₂ (z w)) (by positivity))

 theorem integrable_compactTest_fderiv_apply {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {z g : Ω → E} (hz : Measurable z) (hg : Integrable g μ) :
    Integrable (fun w => fderiv ℝ f (z w) (g w)) μ := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := compactTest_bounds hf hc
  have hm : AEStronglyMeasurable (fun w => fderiv ℝ f (z w) (g w)) μ := by
    have he : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) := by fun_prop
    exact he.comp_aestronglyMeasurable
      (((continuous_compactTest_fderiv hf).measurable.comp hz).aestronglyMeasurable.prodMk
        hg.aestronglyMeasurable)
  apply (hg.norm.const_mul C₁).mono' hm
  filter_upwards [] with w
  exact ((fderiv ℝ f (z w)).le_opNorm (g w)).trans
    (mul_le_mul_of_nonneg_right (b₁ (z w)) (norm_nonneg _))

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)

include hf hc in
 theorem integrable_compactTest_signal_product (hμ : MemLp id 2 prior) (u : ℝ) :
    Integrable (fun p : E × E => fderiv ℝ f (Real.exp u • p.1+p.2) (Real.exp u • p.1))
      (prior.prod (stdGaussian E)) := by
  apply integrable_compactTest_fderiv_apply hf hc (by fun_prop)
  exact ((hμ.integrable (by norm_num)).smul (Real.exp u)).comp_fst (stdGaussian E)

include hf hc in
 theorem integrable_compactTest_noise_product (u : ℝ) :
    Integrable (fun p : E × E => fderiv ℝ f (Real.exp u • p.1+p.2) p.2)
      (prior.prod (stdGaussian E)) := by
  apply integrable_compactTest_fderiv_apply hf hc (by fun_prop)
  exact (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable (by norm_num) |>.comp_snd prior

 theorem integrable_outputLaw_id (hμ : MemLp id 2 prior) (u : ℝ) :
    Integrable (id : E → E) (outputLaw prior u) := by
  change Integrable id ((prior.prod (stdGaussian E)).map (fun p => Real.exp u • p.1+p.2))
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have hs : Integrable (fun p : E × E => Real.exp u • p.1) (prior.prod (stdGaussian E)) :=
    ((hμ.integrable (by norm_num)).smul (Real.exp u)).comp_fst (stdGaussian E)
  have hg : Integrable (fun p : E × E => p.2) (prior.prod (stdGaussian E)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable (by norm_num) |>.comp_snd prior
  exact hs.add hg

include hf hc in
 theorem integrable_compactTest_output_pair (hμ : MemLp id 2 prior) (u : ℝ) :
    Integrable (fun z => fderiv ℝ f z z) (outputLaw prior u) :=
  integrable_compactTest_fderiv_apply hf hc measurable_id (integrable_outputLaw_id prior hμ u)

end SqrtDiffusion.Channel
