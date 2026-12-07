import SqrtDiffusion.Probability.Hellinger

/-! Event-probability transfer for the unhalved squared Hellinger convention. -/

open MeasureTheory

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measureReal_le_two_mul_add_two_mul_squaredHellinger
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (s : Set Ω) :
    Q.real s ≤ 2 * P.real s + 2 * squaredHellinger P Q := by
  let ρ := P + Q
  let d := fun x ↦ (sqrtDensity P ρ x - sqrtDensity Q ρ x) ^ 2
  have hP : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hiP : Integrable (fun x ↦ (P.rnDeriv ρ x).toReal) ρ := by
    simpa only [sqrtDensity_sq] using (memLp_sqrtDensity P ρ).integrable_sq
  have hiQ : Integrable (fun x ↦ (Q.rnDeriv ρ x).toReal) ρ := by
    simpa only [sqrtDensity_sq] using (memLp_sqrtDensity Q ρ).integrable_sq
  have hid : Integrable d ρ := integrable_sq_sub_sqrtDensity P Q ρ
  have hlocal : (∫ x in s, (Q.rnDeriv ρ x).toReal ∂ρ) ≤
      ∫ x in s, 2 * (P.rnDeriv ρ x).toReal + 2 * d x ∂ρ := by
    apply integral_mono hiQ.integrableOn
      ((hiP.integrableOn.const_mul 2).add (hid.integrableOn.const_mul 2))
    intro x
    dsimp [d]
    nlinarith [sqrtDensity_sq P ρ x, sqrtDensity_sq Q ρ x,
      sq_nonneg (2 * sqrtDensity P ρ x - sqrtDensity Q ρ x)]
  rw [Measure.setIntegral_toReal_rnDeriv hQ s,
    integral_add (hiP.integrableOn.const_mul 2) (hid.integrableOn.const_mul 2),
    integral_const_mul, integral_const_mul, Measure.setIntegral_toReal_rnDeriv hP s] at hlocal
  have hrestriction : (∫ x in s, d x ∂ρ) ≤ squaredHellinger P Q :=
    setIntegral_le_integral hid (Filter.Eventually.of_forall fun x ↦
      sq_nonneg (sqrtDensity P ρ x - sqrtDensity Q ρ x))
  linarith

end SqrtDiffusion
