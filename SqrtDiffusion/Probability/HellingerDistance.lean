import SqrtDiffusion.Probability.Hellinger

/-! The triangle inequality for the unhalved Hellinger distance. -/

open MeasureTheory

namespace SqrtDiffusion.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem sqrt_integral_sq_eq_norm_toLp (μ : Measure Ω) (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    Real.sqrt (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖ := by
  have hsq : (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    simp [hx, pow_two]
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]

end SqrtDiffusion.Probability

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem sqrt_squaredHellinger_eq_norm (P Q ρ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite ρ]
    (hP : P ≪ ρ) (hQ : Q ≪ ρ) :
    Real.sqrt (squaredHellinger P Q) =
      ‖(memLp_sqrtDensity P ρ).toLp (sqrtDensity P ρ) -
        (memLp_sqrtDensity Q ρ).toLp (sqrtDensity Q ρ)‖ := by
  rw [squaredHellinger_eq_integral P Q ρ hP hQ]
  exact sqrt_integral_sq_eq_norm_toLp ρ
    (fun x ↦ sqrtDensity P ρ x - sqrtDensity Q ρ x)
    ((memLp_sqrtDensity P ρ).sub (memLp_sqrtDensity Q ρ))

theorem sqrt_squaredHellinger_triangle (P Q R : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    Real.sqrt (squaredHellinger P R) ≤
      Real.sqrt (squaredHellinger P Q) + Real.sqrt (squaredHellinger Q R) := by
  let ρ := (P + Q) + R
  have hP : P ≪ ρ :=
    (Measure.AbsolutelyContinuous.rfl.add_right Q).add_right R
  have hQ : Q ≪ ρ :=
    (Measure.AbsolutelyContinuous.rfl.add_right' P).add_right R
  have hR : R ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' (P + Q)
  rw [sqrt_squaredHellinger_eq_norm P R ρ hP hR,
    sqrt_squaredHellinger_eq_norm P Q ρ hP hQ,
    sqrt_squaredHellinger_eq_norm Q R ρ hQ hR]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem abs_sqrt_squaredHellinger_sub_le (P Q R : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    |Real.sqrt (squaredHellinger P R) - Real.sqrt (squaredHellinger Q R)| ≤
      Real.sqrt (squaredHellinger P Q) := by
  have hP := sqrt_squaredHellinger_triangle P Q R
  have hQ := sqrt_squaredHellinger_triangle Q P R
  rw [squaredHellinger_comm Q P] at hQ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A uniform perturbation bound, useful when reference laws are regularized. -/
theorem abs_squaredHellinger_sub_le (P Q R : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    |squaredHellinger P R - squaredHellinger Q R| ≤
      2 * Real.sqrt 2 * Real.sqrt (squaredHellinger P Q) := by
  have hfactor : squaredHellinger P R - squaredHellinger Q R =
      (Real.sqrt (squaredHellinger P R) - Real.sqrt (squaredHellinger Q R)) *
        (Real.sqrt (squaredHellinger P R) + Real.sqrt (squaredHellinger Q R)) := by
    nlinarith only [Real.sq_sqrt (squaredHellinger_nonneg P R),
      Real.sq_sqrt (squaredHellinger_nonneg Q R)]
  have hsum : Real.sqrt (squaredHellinger P R) + Real.sqrt (squaredHellinger Q R) ≤
      2 * Real.sqrt 2 := by
    have hP := Real.sqrt_le_sqrt (squaredHellinger_le_two P R)
    have hQ := Real.sqrt_le_sqrt (squaredHellinger_le_two Q R)
    linarith
  rw [hfactor, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc
    _ ≤ Real.sqrt (squaredHellinger P Q) * (2 * Real.sqrt 2) :=
      mul_le_mul (abs_sqrt_squaredHellinger_sub_le P Q R) hsum
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

end SqrtDiffusion
