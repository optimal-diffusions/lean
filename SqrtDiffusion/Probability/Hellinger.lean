import SqrtDiffusion.Probability.Density
import Mathlib.Tactic.Ring

/-!
# Unhalved squared Hellinger distance for probability measures

The canonical ambient measure is P + Q. In particular, the definition allows
mutually singular laws. The common-density formula is justified below for
any sigma-finite measure dominating both laws.

Hellinger is defined here in the unhalved normalization.
-/

open MeasureTheory
open scoped ENNReal

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def squaredHellinger (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ℝ :=
  ∫ x, (sqrtDensity P (P + Q) x - sqrtDensity Q (P + Q) x) ^ 2 ∂(P + Q)

theorem squaredHellinger_nonneg (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ squaredHellinger P Q :=
  integral_sq_sub_sqrtDensity_nonneg P Q (P + Q)

@[simp]
theorem squaredHellinger_self (P : Measure Ω) [IsProbabilityMeasure P] :
    squaredHellinger P P = 0 := by
  simp [squaredHellinger]

theorem squaredHellinger_comm (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    squaredHellinger P Q = squaredHellinger Q P := by
  unfold squaredHellinger
  rw [add_comm Q P]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ ↦ sub_sq_comm _ _

theorem squaredHellinger_le_two (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    squaredHellinger P Q ≤ 2 := by
  have hP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  simpa [squaredHellinger, one_add_one_eq_two] using
    integral_sq_sub_sqrtDensity_le P Q (P + Q) hP hQ

/-- The common-dominating-measure formula, with no mutual AC requirement. -/
theorem squaredHellinger_eq_integral (P Q ρ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite ρ]
    (hP : P ≪ ρ) (hQ : Q ≪ ρ) :
    squaredHellinger P Q =
      ∫ x, (sqrtDensity P ρ x - sqrtDensity Q ρ x) ^ 2 ∂ρ := by
  have hPs : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQs : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hsum : P + Q ≪ ρ := hP.add_left hQ
  have hPfactor := sqrtDensity_mul_sqrtDensity_ae P (P + Q) ρ hPs
  have hQfactor := sqrtDensity_mul_sqrtDensity_ae Q (P + Q) ρ hQs
  calc
    squaredHellinger P Q =
        ∫ x, ((P + Q).rnDeriv ρ x).toReal *
          (sqrtDensity P (P + Q) x - sqrtDensity Q (P + Q) x) ^ 2 ∂ρ :=
      (integral_toReal_rnDeriv_mul hsum).symm
    _ = ∫ x, (sqrtDensity P ρ x - sqrtDensity Q ρ x) ^ 2 ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hPfactor, hQfactor] with x hxP hxQ
      rw [← hxP, ← hxQ, ← sqrtDensity_sq (P + Q) ρ x]
      ring

end SqrtDiffusion

