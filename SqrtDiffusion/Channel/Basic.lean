/-
# Everywhere-defined Gaussian quadratic tilts

Reusable foundation for the normalized channel. The prior may be singular.
This file proves normalization and joint kernel measurability; it does not yet
identify the kernel as the conditional law of the Gaussian channel.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory

namespace SqrtDiffusion.Channel

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def quadraticWeight (a : ℝ) (z x : E) : ℝ :=
  Real.exp (-‖z - a • x‖ ^ 2 / 2)

lemma quadraticWeight_pos (a : ℝ) (z x : E) : 0 < quadraticWeight a z x :=
  Real.exp_pos _

lemma quadraticWeight_le_one (a : ℝ) (z x : E) : quadraticWeight a z x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg ‖z - a • x‖)) (by norm_num)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integrable_quadraticWeight (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) (z : E) :
    Integrable (quadraticWeight a z) μ := by
  apply (integrable_const (1 : ℝ)).mono' (by unfold quadraticWeight; fun_prop)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (quadraticWeight_pos a z x)]
    exact quadraticWeight_le_one a z x

noncomputable def quadraticNormalizer (μ : Measure E) (a : ℝ) (z : E) : ℝ :=
  ∫ x, quadraticWeight a z x ∂μ

lemma quadraticNormalizer_pos (μ : Measure E) [IsFiniteMeasure μ] [NeZero μ]
    (a : ℝ) (z : E) : 0 < quadraticNormalizer μ a z := by
  exact integral_exp_pos (integrable_quadraticWeight μ a z)

lemma quadraticNormalizer_le_one (μ : Measure E) [IsProbabilityMeasure μ]
    (a : ℝ) (z : E) : quadraticNormalizer μ a z ≤ 1 := by
  calc
    quadraticNormalizer μ a z ≤ ∫ _, (1 : ℝ) ∂μ :=
      integral_mono (integrable_quadraticWeight μ a z) (integrable_const 1)
        (quadraticWeight_le_one a z)
    _ = 1 := by simp

noncomputable def quadraticTilt (μ : Measure E) (a : ℝ) (z : E) : Measure E :=
  μ.tilted (fun x => -‖z - a • x‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma quadraticTilt_eq_withDensity (μ : Measure E) (a : ℝ) (z : E) :
    quadraticTilt μ a z =
      μ.withDensity (fun x => ENNReal.ofReal (quadraticWeight a z x / quadraticNormalizer μ a z)) :=
  rfl

lemma isProbabilityMeasure_quadraticTilt (μ : Measure E)
    [IsFiniteMeasure μ] [NeZero μ] (a : ℝ) (z : E) :
    IsProbabilityMeasure (quadraticTilt μ a z) := by
  exact isProbabilityMeasure_tilted (integrable_quadraticWeight μ a z)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma quadraticTilt_absolutelyContinuous (μ : Measure E) (a : ℝ) (z : E) :
    quadraticTilt μ a z ≪ μ :=
  tilted_absolutelyContinuous _ _

lemma absolutelyContinuous_quadraticTilt (μ : Measure E)
    [IsFiniteMeasure μ] (a : ℝ) (z : E) : μ ≪ quadraticTilt μ a z := by
  exact absolutelyContinuous_tilted (integrable_quadraticWeight μ a z)


lemma measurable_quadraticWeight :
    Measurable (fun p : (ℝ × E) × E => quadraticWeight p.1.1 p.1.2 p.2) := by
  unfold quadraticWeight
  fun_prop

lemma measurable_quadraticNormalizer (μ : Measure E) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × E => quadraticNormalizer μ p.1 p.2) := by
  exact measurable_quadraticWeight.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_normalizedWeight (μ : Measure E) [IsFiniteMeasure μ] :
    Measurable (fun p : (ℝ × E) × E =>
      ENNReal.ofReal (quadraticWeight p.1.1 p.1.2 p.2 / quadraticNormalizer μ p.1.1 p.1.2)) := by
  exact (measurable_quadraticWeight.div ((measurable_quadraticNormalizer μ).comp measurable_fst)).ennreal_ofReal

noncomputable def quadraticKernel (μ : Measure E) [IsFiniteMeasure μ] :
    ProbabilityTheory.Kernel (ℝ × E) E where
  toFun p := quadraticTilt μ p.1 p.2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [quadraticTilt_eq_withDensity, withDensity_apply _ hs]
    exact Measurable.setLIntegral_kernel_prod_right
      (κ := ProbabilityTheory.Kernel.const (ℝ × E) μ)
      (f := fun p x => ENNReal.ofReal (quadraticWeight p.1 p.2 x / quadraticNormalizer μ p.1 p.2))
      (measurable_normalizedWeight μ) hs

lemma quadraticKernel_apply (μ : Measure E) [IsFiniteMeasure μ] (p : ℝ × E) :
    quadraticKernel μ p = quadraticTilt μ p.1 p.2 := rfl

instance isMarkovKernel_quadraticKernel (μ : Measure E)
    [IsFiniteMeasure μ] [NeZero μ] :
    ProbabilityTheory.IsMarkovKernel (quadraticKernel μ) :=
  ⟨fun p => isProbabilityMeasure_quadraticTilt μ p.1 p.2⟩

end

end SqrtDiffusion.Channel
