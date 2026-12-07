import SqrtDiffusion.Channel.Basic
import SqrtDiffusion.Channel.GaussianDensity
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Channel
noncomputable section

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def gaussianConstant (ι : Type*) [Fintype ι] : ℝ :=
  ((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι

lemma gaussianConstant_pos : 0 < gaussianConstant ι := by
  unfold gaussianConstant
  positivity

def scaledJoint (μ : Measure E) (a : ℝ) : Measure (E × E) :=
  (μ.prod (stdGaussian E)).map (fun p => (p.1, a • p.1 + p.2))

def scaledOutput (μ : Measure E) (a : ℝ) : Measure E :=
  (μ.prod (stdGaussian E)).map (fun p => a • p.1 + p.2)

def scaledPosterior (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) : Kernel E E :=
  (quadraticKernel μ).comap (fun z => (a, z)) (by fun_prop)

lemma scaledPosterior_apply (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) (z : E) :
    scaledPosterior μ a z = quadraticTilt μ a z := rfl

instance scaledPosterior_isMarkov (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) :
    IsMarkovKernel (scaledPosterior μ a) := by
  unfold scaledPosterior
  infer_instance

lemma scaledJoint_snd (μ : Measure E) (a : ℝ) :
    (scaledJoint μ a).snd = scaledOutput μ a := by
  exact Measure.snd_map_prodMk (by fun_prop) (by fun_prop)

lemma scaledJoint_swap_density (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) :
    (scaledJoint μ a).map Prod.swap =
      ((volume : Measure E).prod μ).withDensity (fun p =>
        ENNReal.ofReal (gaussianConstant ι * quadraticWeight a p.1 p.2)) := by
  rw [scaledJoint, signal_joint_eq_withDensity]
  change ((μ.prod volume).withDensity _).map (MeasurableEquiv.prodComm : E × E ≃ᵐ E × E) = _
  rw [map_withDensity_equiv _ _ _ (by fun_prop)]
  rw [show (μ.prod volume).map (MeasurableEquiv.prodComm : E × E ≃ᵐ E × E) =
    (volume : Measure E).prod μ from Measure.prod_swap]
  rfl

lemma scaled_disintegration (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) :
    ((volume : Measure E).withDensity (fun z =>
      ENNReal.ofReal (gaussianConstant ι * quadraticNormalizer μ a z))) ⊗ₘ
        scaledPosterior μ a = (scaledJoint μ a).map Prod.swap := by
  let d : E → E → ℝ≥0∞ := fun z x =>
    ENNReal.ofReal (quadraticWeight a z x / quadraticNormalizer μ a z)
  have hN := (measurable_quadraticNormalizer μ).comp
    (show Measurable (fun z : E => (a, z)) from measurable_const.prodMk measurable_id)
  have hd : Measurable (Function.uncurry d) := by
    change Measurable (fun p : E × E => ENNReal.ofReal
      (quadraticWeight a p.1 p.2 / quadraticNormalizer μ a p.1))
    have hw : Measurable (fun p : E × E => quadraticWeight a p.1 p.2) := by
      unfold quadraticWeight
      fun_prop
    exact (hw.div (hN.comp measurable_fst)).ennreal_ofReal
  have hkernel : scaledPosterior μ a = (Kernel.const E μ).withDensity d := by
    ext z s
    rw [Kernel.withDensity_apply _ hd]
    rfl
  have : IsMarkovKernel ((Kernel.const E μ).withDensity d) := by
    rw [← hkernel]
    infer_instance
  rw [hkernel, Measure.withDensity_compProd_withDensity (by fun_prop) hd,
    Measure.compProd_const, scaledJoint_swap_density]
  congr 1
  funext p
  change ENNReal.ofReal (gaussianConstant ι * quadraticNormalizer μ a p.1) *
    ENNReal.ofReal (quadraticWeight a p.1 p.2 / quadraticNormalizer μ a p.1) = _
  rw [← ENNReal.ofReal_mul (mul_nonneg gaussianConstant_pos.le (quadraticNormalizer_pos μ a p.1).le)]
  congr 1
  field_simp [(quadraticNormalizer_pos μ a p.1).ne']

lemma scaledOutput_eq_withDensity (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) :
    scaledOutput μ a = (volume : Measure E).withDensity (fun z =>
      ENNReal.ofReal (gaussianConstant ι * quadraticNormalizer μ a z)) := by
  have h := congrArg Measure.fst (scaled_disintegration μ a)
  rw [Measure.fst_compProd, Measure.fst_map_swap, scaledJoint_snd] at h
  exact h.symm

lemma scaledOutput_compProd_posterior (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) :
    scaledOutput μ a ⊗ₘ scaledPosterior μ a = (scaledJoint μ a).map Prod.swap := by
  rw [scaledOutput_eq_withDensity]
  exact scaled_disintegration μ a

/- Normalized, unit-noise channel. The posterior always lives on the original data. -/
def jointLaw (μ : Measure E) (u : ℝ) : Measure (E × E) :=
  (scaledJoint μ (Real.exp u)).map Prod.swap

def outputLaw (μ : Measure E) (u : ℝ) : Measure E :=
  scaledOutput μ (Real.exp u)

def posteriorKernel (μ : Measure E) [IsFiniteMeasure μ] : Kernel (ℝ × E) E :=
  (quadraticKernel μ).comap (fun p => (Real.exp p.1, p.2)) (by fun_prop)

def posterior (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : Kernel E E :=
  scaledPosterior μ (Real.exp u)

def normalizer (μ : Measure E) (u : ℝ) (z : E) : ℝ :=
  quadraticNormalizer μ (Real.exp u) z

def outputDensity (μ : Measure E) (u : ℝ) (z : E) : ℝ :=
  gaussianConstant ι * normalizer μ u z

lemma posteriorKernel_apply (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) :
    posteriorKernel μ (u, z) = posterior μ u z := rfl

instance posteriorKernel_isMarkov (μ : Measure E) [IsProbabilityMeasure μ] :
    IsMarkovKernel (posteriorKernel μ) := by
  unfold posteriorKernel
  infer_instance

instance posterior_isMarkov (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    IsMarkovKernel (posterior μ u) := by
  unfold posterior
  infer_instance

lemma normalizer_pos (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    0 < normalizer μ u z := quadraticNormalizer_pos μ (Real.exp u) z

lemma normalizer_le_one (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    normalizer μ u z ≤ 1 := quadraticNormalizer_le_one μ (Real.exp u) z

lemma outputDensity_pos (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    0 < outputDensity μ u z := mul_pos gaussianConstant_pos (normalizer_pos μ u z)

lemma measurable_normalizer (μ : Measure E) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × E => normalizer μ p.1 p.2) := by
  have h := (measurable_quadraticNormalizer μ).comp
    (show Measurable (fun p : ℝ × E => (Real.exp p.1, p.2)) from by fun_prop)
  exact h

lemma measurable_outputDensity (μ : Measure E) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × E => outputDensity μ p.1 p.2) :=
  measurable_const.mul (measurable_normalizer μ)

lemma posterior_eq_withDensity (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    posterior μ u z = μ.withDensity (fun x => ENNReal.ofReal
      (Real.exp (-‖z - Real.exp u • x‖ ^ 2 / 2) / normalizer μ u z)) := rfl

lemma outputLaw_eq_withDensity (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    outputLaw μ u = (volume : Measure E).withDensity (fun z => ENNReal.ofReal (outputDensity μ u z)) :=
  scaledOutput_eq_withDensity μ (Real.exp u)

lemma posterior_disintegration (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    outputLaw μ u ⊗ₘ posterior μ u = jointLaw μ u :=
  scaledOutput_compProd_posterior μ (Real.exp u)

lemma jointLaw_eq_map (μ : Measure E) (u : ℝ) :
    jointLaw μ u = (μ.prod (stdGaussian E)).map
      (fun p => (Real.exp u • p.1 + p.2, p.1)) := by
  rw [jointLaw, scaledJoint, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance outputLaw_isProbability (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    IsProbabilityMeasure (outputLaw μ u) := by
  unfold outputLaw scaledOutput
  infer_instance

instance jointLaw_isProbability (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    IsProbabilityMeasure (jointLaw μ u) := by
  rw [jointLaw_eq_map]
  infer_instance

lemma posterior_absolutelyContinuous (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    posterior μ u z ≪ μ := quadraticTilt_absolutelyContinuous μ (Real.exp u) z

lemma absolutelyContinuous_posterior (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    μ ≪ posterior μ u z := absolutelyContinuous_quadraticTilt μ (Real.exp u) z

lemma posterior_eq_gaussian_ratio (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    posterior μ u z = μ.withDensity (fun x => ENNReal.ofReal
      ((gaussianConstant ι * Real.exp (-‖z - Real.exp u • x‖ ^ 2 / 2)) / outputDensity μ u z)) := by
  rw [posterior_eq_withDensity]
  congr 1
  funext x
  congr 1
  unfold outputDensity
  field_simp [(gaussianConstant_pos (ι := ι)).ne', (normalizer_pos μ u z).ne']

end
end SqrtDiffusion.Channel
