import SqrtDiffusion.Probability.HellingerLikelihood

/-!
# Hellinger formulas including singular mass

The reference-density formula retains the missing mass 1 − ∫ dQ/dP. It is
valid without Q ≪ P and is the bridge for a direct singular-aware proof of
adaptive comparison.
-/

open MeasureTheory

namespace SqrtDiffusion.Probability

private theorem mul_sqrt_div (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * Real.sqrt (q / p) = Real.sqrt p * Real.sqrt q := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have hs : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hp (Ne.symm hp0))).ne'
  rw [Real.sqrt_div hq]
  calc
    _ = (Real.sqrt p) ^ 2 * Real.sqrt q / Real.sqrt p := by rw [Real.sq_sqrt hp]; ring
    _ = _ := by field_simp

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integral_sqrtDensity_eq_integral_mul (P Q ρ : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite ρ]
    (hP : P ≪ ρ) (hQ : Q ≪ ρ) :
    (∫ x, sqrtDensity Q P x ∂P) =
      ∫ x, sqrtDensity P ρ x * sqrtDensity Q ρ x ∂ρ := by
  have hratio : sqrtDensity Q P =ᵐ[P] fun x ↦
      Real.sqrt ((Q.rnDeriv ρ x).toReal / (P.rnDeriv ρ x).toReal) := by
    filter_upwards [Measure.rnDeriv_eq_div hQ hP] with x hx
    simp only [sqrtDensity, hx, ENNReal.toReal_div]
  calc
    _ = ∫ x, Real.sqrt ((Q.rnDeriv ρ x).toReal / (P.rnDeriv ρ x).toReal) ∂P :=
      integral_congr_ae hratio
    _ = ∫ x, (P.rnDeriv ρ x).toReal *
        Real.sqrt ((Q.rnDeriv ρ x).toReal / (P.rnDeriv ρ x).toReal) ∂ρ :=
      (integral_toReal_rnDeriv_mul hP).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ mul_sqrt_div _ _
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end SqrtDiffusion.Probability

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem squaredHellinger_eq_two_sub_integral_sqrtDensity (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    squaredHellinger P Q = 2 - 2 * ∫ x, sqrtDensity Q P x ∂P := by
  let ρ := P + Q
  let p := sqrtDensity P ρ
  let q := sqrtDensity Q ρ
  have hP : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hip : Integrable (fun x ↦ p x ^ 2) ρ := (memLp_sqrtDensity P ρ).integrable_sq
  have hiq : Integrable (fun x ↦ q x ^ 2) ρ := (memLp_sqrtDensity Q ρ).integrable_sq
  have hipq : Integrable (fun x ↦ p x * q x) ρ :=
    (memLp_sqrtDensity P ρ).integrable_mul (memLp_sqrtDensity Q ρ)
  have hexpand : squaredHellinger P Q =
      (∫ x, p x ^ 2 ∂ρ) + (∫ x, q x ^ 2 ∂ρ) - 2 * ∫ x, p x * q x ∂ρ := by
    calc
      _ = ∫ x, p x ^ 2 + q x ^ 2 - 2 * (p x * q x) ∂ρ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ by dsimp [p, q, ρ]; ring
      _ = _ := by
        have hiadd : Integrable (fun x ↦ p x ^ 2 + q x ^ 2) ρ := hip.add hiq
        rw [integral_sub hiadd (hipq.const_mul 2), integral_add hip hiq, integral_const_mul]
  have hp : ∫ x, p x ^ 2 ∂ρ = 1 := by simpa [p] using integral_sq_sqrtDensity P ρ hP
  have hq : ∫ x, q x ^ 2 ∂ρ = 1 := by simpa [q] using integral_sq_sqrtDensity Q ρ hQ
  rw [hexpand, hp, hq, integral_sqrtDensity_eq_integral_mul P Q ρ hP hQ]
  norm_num [p, q]

/-- The ordinary RN formula plus the mass of the singular part. -/
theorem squaredHellinger_eq_integral_rnDeriv_add_defect (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    squaredHellinger P Q =
      (∫ x, (Real.sqrt ((Q.rnDeriv P x).toReal) - 1) ^ 2 ∂P) +
        1 - ∫ x, (Q.rnDeriv P x).toReal ∂P := by
  let r := sqrtDensity Q P
  have hi : Integrable r P := (memLp_sqrtDensity Q P).integrable one_le_two
  have hi2 : Integrable (fun x ↦ r x ^ 2) P := (memLp_sqrtDensity Q P).integrable_sq
  have hexpand : (∫ x, (r x - 1) ^ 2 ∂P) =
      (∫ x, r x ^ 2 ∂P) + 1 - 2 * ∫ x, r x ∂P := by
    calc
      _ = ∫ x, r x ^ 2 + 1 - 2 * r x ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ by ring
      _ = _ := by
        have hiadd : Integrable (fun x ↦ r x ^ 2 + 1) P := hi2.add (integrable_const 1)
        rw [integral_sub hiadd (hi.const_mul 2), integral_add hi2 (integrable_const 1), integral_const_mul]
        simp
  rw [squaredHellinger_eq_two_sub_integral_sqrtDensity]
  change 2 - 2 * (∫ x, r x ∂P) = (∫ x, (r x - 1) ^ 2 ∂P) + 1 - _
  rw [hexpand]
  simp only [r, sqrtDensity_sq]
  ring

end SqrtDiffusion
