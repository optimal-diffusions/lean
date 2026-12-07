import SqrtDiffusion.Probability.Hellinger
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurability of conditional squared Hellinger distance

The measure-level definition requires no countability hypothesis. This kernel
interface uses Mathlib's jointly measurable Radon–Nikodym derivative, requiring
a countable source or a countably generated target measurable space.
-/

open MeasureTheory ProbabilityTheory

namespace SqrtDiffusion

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- Local squared Hellinger errors form a measurable function of history. -/
theorem measurable_squaredHellinger_kernel (κ η : Kernel α β)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable (fun a ↦ squaredHellinger (κ a) (η a)) := by
  let f : α → β → ℝ := fun a x ↦
    (Real.sqrt ((Kernel.rnDeriv κ (κ + η) a x).toReal) -
      Real.sqrt ((Kernel.rnDeriv η (κ + η) a x).toReal)) ^ 2
  have hf : Measurable (Function.uncurry f) := by
    exact (((Kernel.measurable_rnDeriv κ (κ + η)).ennreal_toReal.sqrt).sub
      ((Kernel.measurable_rnDeriv η (κ + η)).ennreal_toReal.sqrt)).pow_const 2
  have hi : Measurable (fun a ↦ ∫ x, f a x ∂(κ + η) a) :=
    (hf.stronglyMeasurable.integral_kernel_prod_right).measurable
  convert hi using 1
  ext a
  unfold squaredHellinger
  rw [add_apply]
  apply integral_congr_ae
  have hκ := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := κ + η) (a := a)
  have hη := Kernel.rnDeriv_eq_rnDeriv_measure (κ := η) (η := κ + η) (a := a)
  filter_upwards [hκ, hη] with x hxκ hxη
  simp only [f, Probability.sqrtDensity, hxκ, hxη, add_apply]

/-- Bounded local errors are integrable under every finite history law. -/
theorem integrable_squaredHellinger_kernel (μ : Measure α) [IsFiniteMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Integrable (fun a ↦ squaredHellinger (κ a) (η a)) μ := by
  apply Integrable.of_bound
    (measurable_squaredHellinger_kernel κ η).aestronglyMeasurable 2
  exact Filter.Eventually.of_forall fun a ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (squaredHellinger_nonneg (κ a) (η a))]
    exact squaredHellinger_le_two (κ a) (η a)

end SqrtDiffusion
