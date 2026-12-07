import SqrtDiffusion.Probability.HellingerLikelihood
import SqrtDiffusion.Probability.KernelHellinger
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# One-step adaptive comparison in the absolutely continuous phase

The expectation of the local Hellinger error is under the first law. These
estimates do not yet prove finite sequential composition or singular-kernel
regularization.
-/

open MeasureTheory ProbabilityTheory

namespace SqrtDiffusion

open Probability

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- One-step recurrence for the absolutely continuous likelihood potential. -/
theorem integral_triangularDiscrim_rnDeriv_compProd_le
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hηκ : ∀ a, η a ≪ κ a) :
    (∫ p, triangularDiscrim (((Q ⊗ₘ η).rnDeriv (P ⊗ₘ κ) p).toReal) ∂(P ⊗ₘ κ)) ≤
      (∫ a, triangularDiscrim ((Q.rnDeriv P a).toReal) ∂P) +
        4 * ∫ a, squaredHellinger (κ a) (η a) ∂P := by
  let θ := fun a ↦ (Q.rnDeriv P a).toReal
  let t := fun a b ↦ (Kernel.rnDeriv η κ a b).toReal
  let f := fun p : α × β ↦ triangularDiscrim (θ p.1 * t p.1 p.2)
  have hfactor : (fun p ↦ triangularDiscrim
      (((Q ⊗ₘ η).rnDeriv (P ⊗ₘ κ) p).toReal)) =ᵐ[P ⊗ₘ κ] f := by
    filter_upwards [rnDeriv_measure_compProd Q P η κ] with p hp
    simp only [f, θ, t, hp, ENNReal.toReal_mul]
  have hif : Integrable f (P ⊗ₘ κ) :=
    (integrable_triangularDiscrim (P ⊗ₘ κ) _
      (integrable_toReal_rnDeriv (P ⊗ₘ κ) (Q ⊗ₘ η))
      ((Q ⊗ₘ η).measurable_rnDeriv (P ⊗ₘ κ)).ennreal_toReal
      (fun _ ↦ ENNReal.toReal_nonneg)).congr hfactor
  have hiθ : Integrable (fun a ↦ triangularDiscrim (θ a)) P :=
    integrable_triangularDiscrim P θ (integrable_toReal_rnDeriv P Q)
      (Q.measurable_rnDeriv P).ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg)
  have hiH := integrable_squaredHellinger_kernel P κ η
  have hrow (a : α) : (∫ b, f (a, b) ∂κ a) ≤
      triangularDiscrim (θ a) + 4 * squaredHellinger (κ a) (η a) := by
    calc
      _ = ∫ b, triangularDiscrim (θ a * ((η a).rnDeriv (κ a) b).toReal) ∂κ a := by
        apply integral_congr_ae
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := η) (η := κ) (a := a)] with b hb
        simp only [f, t, hb]
      _ ≤ _ := integral_triangularDiscrim_mul_rnDeriv_le (κ a) (η a) (hηκ a)
        (θ a) ENNReal.toReal_nonneg
  calc
    _ = ∫ p, f p ∂(P ⊗ₘ κ) := integral_congr_ae hfactor
    _ = ∫ a, ∫ b, f (a, b) ∂κ a ∂P := Measure.integral_compProd hif
    _ ≤ ∫ a, triangularDiscrim (θ a) + 4 * squaredHellinger (κ a) (η a) ∂P := by
      apply integral_mono_of_nonneg _ (hiθ.add (hiH.const_mul 4))
        (Filter.Eventually.of_forall hrow)
      exact Filter.Eventually.of_forall fun a ↦ integral_nonneg fun b ↦
        triangularDiscrim_nonneg _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = _ := by rw [integral_add hiθ (hiH.const_mul 4), integral_const_mul]

/-- The corresponding one-step Hellinger bound, with all AC assumptions visible. -/
theorem squaredHellinger_compProd_le_integral_triangularDiscrim
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hQP : Q ≪ P) (hηκ : ∀ a, η a ≪ κ a) :
    squaredHellinger (P ⊗ₘ κ) (Q ⊗ₘ η) ≤
      (∫ a, triangularDiscrim ((Q.rnDeriv P a).toReal) ∂P) +
        4 * ∫ a, squaredHellinger (κ a) (η a) ∂P := by
  exact (squaredHellinger_le_integral_triangularDiscrim (P ⊗ₘ κ) (Q ⊗ₘ η)
    (hQP.compProd (Filter.Eventually.of_forall hηκ))).trans
    (integral_triangularDiscrim_rnDeriv_compProd_le P Q κ η hηκ)

end SqrtDiffusion
