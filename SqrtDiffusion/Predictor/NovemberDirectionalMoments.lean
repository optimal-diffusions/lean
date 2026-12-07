import SqrtDiffusion.Predictor.NovemberWeightedFrobenius

/-! Positive endpoint moments control complex directional second moments.
Only the Frobenius norm is used; no trace-to-operator estimate enters. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℂ ι
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def realCoords (v : F) : E := WithLp.toLp 2 (fun i => (v i).re)
private def imagCoords (v : F) : E := WithLp.toLp 2 (fun i => (v i).im)

private theorem complex_projection_norm_sq (v : F) (x : E) :
    ‖complexBilinearRealDot v x‖^2 = ⟪realCoords v,x⟫^2 + ⟪imagCoords v,x⟫^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hre : (complexBilinearRealDot v x).re = ⟪realCoords v,x⟫ := by
    simp [complexBilinearRealDot, EuclideanSpace.inner_eq_star_dotProduct,
      realCoords, dotProduct, mul_comm]
  have him : (complexBilinearRealDot v x).im = ⟪imagCoords v,x⟫ := by
    simp [complexBilinearRealDot, EuclideanSpace.inner_eq_star_dotProduct,
      imagCoords,dotProduct,mul_comm]
  rw [hre,him]
  ring

private theorem real_imag_coords_norm_sq (v : F) :
    ‖realCoords v‖^2+‖imagCoords v‖^2 = ‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (v i).re^2+(v i).im^2 = ‖v i‖^2
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- The complex test can have arbitrary phase without an ambient dimension
factor: the real and imaginary projections have squared norms adding to
the squared norm of the test. -/
theorem integral_weighted_complexProjection_sq_le (X : Ω → E) (hX : Measurable X)
    (r : Ω → ℝ) (hr : Measurable r) (hr₀ : ∀ x, 0 ≤ r x)
    (hi : Integrable (fun x => r x * ‖X x‖^2) μ) (v : F) :
    (∫ x, r x * ‖complexBilinearRealDot v (X x)‖^2 ∂μ) ≤
      ‖v‖^2 * Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r X)) := by
  have hI (β : E) : Integrable (fun x => r x * ⟪β,X x⟫^2) μ := by
    refine (hi.const_mul (‖β‖^2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hr₀ x) (sq_nonneg _))]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm β (X x)) 2
    rw [sq_abs,mul_pow] at h
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (hr₀ x)
  simp_rw [complex_projection_norm_sq,mul_add]
  rw [integral_add (hI _) (hI _)]
  have hj (i j : ι) : Integrable (fun x => r x*(X x i*X x j)) μ := by
    refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hr₀ x), ← Real.norm_eq_abs,
      norm_mul,pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
        (norm_nonneg _) (norm_nonneg _)) (hr₀ x)
  refine (add_le_add
    (integral_weighted_projection_sq_le r X (realCoords v) hj)
    (integral_weighted_projection_sq_le r X (imagCoords v) hj)).trans_eq ?_
  rw [← mul_add,real_imag_coords_norm_sq,mul_comm]

end SqrtDiffusion.Posterior
