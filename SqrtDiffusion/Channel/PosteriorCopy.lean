import SqrtDiffusion.Channel.TimeScore
import SqrtDiffusion.Channel.Averaging
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def posteriorCopyNoiseInner (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z x x' : E) : ℝ :=
  inner ℝ (z-Real.exp u • x) (Real.exp u • x'-Real.exp u • x)
lemma posteriorCopyNoiseInner_expand (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z x x' : E) : posteriorCopyNoiseInner μ u z x x' =
      inner ℝ (z-posteriorMean μ u z) (posteriorFluctuation μ u z x') -
      inner ℝ (z-posteriorMean μ u z) (posteriorFluctuation μ u z x) -
      inner ℝ (posteriorFluctuation μ u z x) (posteriorFluctuation μ u z x') +
      ‖posteriorFluctuation μ u z x‖^2 := by
  unfold posteriorCopyNoiseInner posteriorFluctuation
  simp only [inner_sub_left, inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (Real.exp u • x) (posteriorMean μ u z)]
  ring
lemma integrable_posteriorCopyNoiseInner (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z x' : E) : Integrable (fun x => posteriorCopyNoiseInner μ u z x x') (posterior μ u z) := by
  have hU : MemLp (posteriorFluctuation μ u z) 2 (posterior μ u z) := memLp_posteriorFluctuation μ u z 2
  have hi := hU.integrable (by norm_num)
  simp_rw [posteriorCopyNoiseInner_expand]
  exact (((integrable_const _).sub (hi.const_inner (𝕜 := ℝ) _)).sub
    (hi.inner_const (𝕜 := ℝ) _)).add hU.integrable_norm_pow'
lemma integral_posteriorCopyNoiseInner (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z x' : E) : (∫ x, posteriorCopyNoiseInner μ u z x x' ∂posterior μ u z) =
      inner ℝ (z-posteriorMean μ u z) (posteriorFluctuation μ u z x') +
      operatorTrace (posteriorCovariance μ u z) := by
  have hU : MemLp (posteriorFluctuation μ u z) 2 (posterior μ u z) := memLp_posteriorFluctuation μ u z 2
  have hi := hU.integrable (by norm_num)
  have h1 : Integrable (fun x => inner ℝ (z-posteriorMean μ u z) (posteriorFluctuation μ u z x') -
      inner ℝ (z-posteriorMean μ u z) (posteriorFluctuation μ u z x)) (posterior μ u z) :=
    (integrable_const _).sub (hi.const_inner (𝕜 := ℝ) _)
  have h2 : Integrable (fun x => inner ℝ (z-posteriorMean μ u z) (posteriorFluctuation μ u z x') -
      inner ℝ (z-posteriorMean μ u z) (posteriorFluctuation μ u z x) -
      inner ℝ (posteriorFluctuation μ u z x) (posteriorFluctuation μ u z x')) (posterior μ u z) :=
    h1.sub (hi.inner_const (𝕜 := ℝ) _)
  simp_rw [posteriorCopyNoiseInner_expand]
  rw [integral_add h2 hU.integrable_norm_pow', integral_sub h1 (hi.inner_const (𝕜 := ℝ) _),
    integral_sub (integrable_const _) (hi.const_inner (𝕜 := ℝ) _), integral_posteriorFluctuation_norm_sq]
  simp_rw [real_inner_comm (posteriorFluctuation μ u z x')]
  rw [integral_inner hi, integral_inner hi, integral_posteriorFluctuation]
  simp
lemma integral_integral_posteriorCopyNoiseInner (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    (∫ x', ∫ x, posteriorCopyNoiseInner μ u z x x' ∂posterior μ u z ∂posterior μ u z) =
      operatorTrace (posteriorCovariance μ u z) := by
  simp_rw [integral_posteriorCopyNoiseInner]
  have hi : Integrable (posteriorFluctuation μ u z) (posterior μ u z) :=
    (memLp_posteriorFluctuation μ u z 2).integrable (by norm_num)
  rw [integral_add (hi.const_inner (𝕜 := ℝ) _) (integrable_const _), integral_inner hi,
    integral_posteriorFluctuation]
  simp
noncomputable def posteriorCopyKernel (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : Kernel E (E × E) :=
  (posterior μ u) ×ₖ (posterior μ u)
noncomputable def posteriorCopyLaw (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : Measure (E × (E × E)) :=
  outputLaw μ u ⊗ₘ posteriorCopyKernel μ u
instance posteriorCopyKernel_isMarkov (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    IsMarkovKernel (posteriorCopyKernel μ u) := by unfold posteriorCopyKernel; infer_instance
instance posteriorCopyLaw_isProbability (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    IsProbabilityMeasure (posteriorCopyLaw μ u) := by unfold posteriorCopyLaw; infer_instance
lemma posteriorCopyKernel_apply (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    posteriorCopyKernel μ u z = (posterior μ u z).prod (posterior μ u z) :=
  Kernel.prod_apply _ _ _
lemma posteriorCopyLaw_first_marginal (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    (posteriorCopyLaw μ u).map (fun p => (p.1,p.2.1)) = jointLaw μ u := by
  change (outputLaw μ u ⊗ₘ posteriorCopyKernel μ u).map (Prod.map id Prod.fst) = _
  rw [← Measure.compProd_map measurable_fst]
  rw [← Kernel.fst_eq]
  rw [posteriorCopyKernel, Kernel.fst_prod, posterior_disintegration]
lemma posteriorCopyLaw_second_marginal (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    (posteriorCopyLaw μ u).map (fun p => (p.1,p.2.2)) = jointLaw μ u := by
  change (outputLaw μ u ⊗ₘ posteriorCopyKernel μ u).map (Prod.map id Prod.snd) = _
  rw [← Measure.compProd_map measurable_snd]
  rw [← Kernel.snd_eq]
  rw [posteriorCopyKernel, Kernel.snd_prod, posterior_disintegration]
end SqrtDiffusion.Channel
