import SqrtDiffusion.Algorithm.Execution.InitializationLikelihood
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # Exact joint Gaussian entropy and output initialization inequality -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory InformationTheory Channel
open scoped ENNReal
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

instance initialization_scaledJoint_probability (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (scaledJoint μ a) := by
  unfold scaledJoint
  infer_instance

instance initialization_scaledOutput_probability (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (scaledOutput μ a) := by
  unfold scaledOutput
  infer_instance

variable (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
variable (hμ : MemLp id 2 μ) (a : ℝ)
include hμ

/-- Independence makes the cross term integrable without centering the prior. -/
theorem integrable_initialization_cross :
    Integrable (fun p : E × E => inner ℝ (a • p.1) p.2) (μ.prod (stdGaussian E)) := by
  exact ((hμ.integrable one_le_two).smul a).op_fst_snd
    (by fun_prop) ⟨1, fun x y => by simpa using norm_inner_le_norm (𝕜 := ℝ) x y⟩
    (IsGaussian.integrable_id (μ := stdGaussian E))

theorem integral_initialization_cross :
    (∫ p : E × E, inner ℝ (a • p.1) p.2 ∂μ.prod (stdGaussian E)) = 0 := by
  have h := integral_prod_bilin (innerSL ℝ)
    ((hμ.integrable one_le_two).smul a) (IsGaussian.integrable_id (μ := stdGaussian E))
  change (∫ p : E × E, inner ℝ (a • p.1) p.2 ∂μ.prod (stdGaussian E)) =
    inner ℝ (∫ x, a • x ∂μ) (∫ g : E, g ∂stdGaussian E) at h
  simpa only [integral_id_stdGaussian, inner_zero_right] using h

theorem integrable_initializationJointLogRatio :
    Integrable (initializationJointLogRatio a) (scaledJoint μ a) := by
  rw [scaledJoint]
  apply (integrable_map_measure (measurable_initializationJointLogRatio a).aestronglyMeasurable
    (show Measurable (fun p : E × E => (p.1, a • p.1 + p.2)) by fun_prop).aemeasurable).2
  simp only [Function.comp_def, initializationJointLogRatio_shear]
  exact (integrable_initialization_cross μ hμ a).add
    (((memLp_two_iff_integrable_sq_norm hμ.aestronglyMeasurable).1 hμ).comp_fst _ |>.const_mul (a^2/2))

theorem integral_initializationJointLogRatio :
    (∫ p, initializationJointLogRatio a p ∂scaledJoint μ a) =
      (a ^ 2 / 2) * ∫ x, ‖x‖ ^ 2 ∂μ := by
  rw [scaledJoint, integral_map (by fun_prop)
    (measurable_initializationJointLogRatio a).aestronglyMeasurable]
  simp only [initializationJointLogRatio_shear]
  have hq : Integrable (fun p : E × E => (a^2/2) * ‖p.1‖^2) (μ.prod (stdGaussian E)) :=
    (((memLp_two_iff_integrable_sq_norm hμ.aestronglyMeasurable).1 hμ).comp_fst _).const_mul _
  rw [integral_add (integrable_initialization_cross μ hμ a) hq,
    integral_initialization_cross μ hμ a, zero_add, integral_const_mul, integral_fun_fst (fun x : E => ‖x‖^2)]
  simp

theorem integrable_scaledJoint_llr_initialization :
    Integrable (llr (scaledJoint μ a) (μ.prod (stdGaussian E))) (scaledJoint μ a) :=
  (integrable_initializationJointLogRatio μ hμ a).congr
    (scaledJoint_llr_initialization μ a).symm

/-- Exact entropy identity for the genuine joint; no density assumption on the prior. -/
theorem klDiv_scaledJoint_initialization :
    klDiv (scaledJoint μ a) (μ.prod (stdGaussian E)) =
      ENNReal.ofReal ((a ^ 2 / 2) * ∫ x, ‖x‖ ^ 2 ∂μ) := by
  rw [klDiv_of_ac_of_integrable (scaledJoint_absolutelyContinuous_initialization μ a)
    (integrable_scaledJoint_llr_initialization μ hμ a),
    integral_congr_ae (scaledJoint_llr_initialization μ a),
    integral_initializationJointLogRatio μ hμ a]
  simp only [probReal_univ, add_sub_cancel_right]

/-- Projecting the actual joint gives the required mixture inequality, not equality. -/
theorem klDiv_scaledOutput_initialization_le :
    klDiv (scaledOutput μ a) (stdGaussian E) ≤
      ENNReal.ofReal ((a ^ 2 / 2) * ∫ x, ‖x‖ ^ 2 ∂μ) := by
  have h := klDiv_map_le (scaledJoint μ a) (μ.prod (stdGaussian E)) measurable_snd
  rw [← Measure.snd, scaledJoint_snd, ← Measure.snd, Measure.snd_prod,
    klDiv_scaledJoint_initialization μ hμ a] at h
  exact h

theorem klDiv_scaledOutput_initialization_ne_top :
    klDiv (scaledOutput μ a) (stdGaussian E) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_scaledOutput_initialization_le μ hμ a)

theorem klDiv_outputLaw_initialization_le (u : ℝ) :
    klDiv (outputLaw μ u) (stdGaussian E) ≤
      ENNReal.ofReal (((Real.exp u) ^ 2 / 2) * ∫ x, ‖x‖ ^ 2 ∂μ) :=
  klDiv_scaledOutput_initialization_le μ hμ (Real.exp u)

end SqrtDiffusion.Algorithm.Execution
