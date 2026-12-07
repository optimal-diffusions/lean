import SqrtDiffusion.Algorithm.Execution.CorrectorClock

/-! # Literal radial clipping to the closed Euclidean ball

At nonnegative radius this is the manuscript's ball clipping. For a negative
radius the same signed radial formula is merely a total extension, and no ball
or norm-bound claim is made. This is not coordinatewise clipping.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def correctorClip (R : ℝ) (v : E) : E :=
  if ‖v‖ ≤ R then v else (R / ‖v‖) • v

@[simp] theorem correctorClip_of_norm_le {R : ℝ} {v : E} (hv : ‖v‖ ≤ R) :
    correctorClip R v = v := ite_eq_left hv

theorem correctorClip_of_norm_gt {R : ℝ} {v : E} (hv : R < ‖v‖) :
    correctorClip R v = (R / ‖v‖) • v := ite_eq_right (not_le.mpr hv)

@[simp] theorem correctorClip_zero_vector (R : ℝ) : correctorClip R (0 : E) = 0 := by
  simp [correctorClip]

@[simp] theorem correctorClip_zero_radius (v : E) : correctorClip 0 v = 0 := by
  by_cases hv : ‖v‖ ≤ 0
  · have hz : v = 0 := norm_eq_zero.mp (le_antisymm hv (norm_nonneg v))
    simp [hz]
  · simp [correctorClip, hv]

theorem norm_correctorClip_le {R : ℝ} (hR : 0 ≤ R) (v : E) : ‖correctorClip R v‖ ≤ R := by
  by_cases hv : ‖v‖ ≤ R
  · simpa only [correctorClip_of_norm_le hv] using hv
  · rw [correctorClip, ite_eq_right hv, norm_smul_of_nonneg (div_nonneg hR (norm_nonneg v))]
    have hn : ‖v‖ ≠ 0 := ne_of_gt (lt_of_le_of_lt hR (lt_of_not_ge hv))
    rw [div_mul_cancel₀ _ hn]

theorem correctorClip_on_sphere {R : ℝ} {v : E} (hv : ‖v‖ = R) : correctorClip R v = v :=
  correctorClip_of_norm_le hv.le

/-- Positive scaling moves the radius as well as the clipped vector. -/
theorem correctorClip_pos_smul {a : ℝ} (ha : 0 < a) (R : ℝ) (v : E) :
    correctorClip (a * R) (a • v) = a • correctorClip R v := by
  have hn : ‖a • v‖ = a * ‖v‖ := norm_smul_of_nonneg ha.le v
  by_cases hv : ‖v‖ ≤ R
  · rw [correctorClip_of_norm_le (by rw [hn]; exact mul_le_mul_of_nonneg_left hv ha.le),
      correctorClip_of_norm_le hv]
  · have hscaled : ¬ ‖a • v‖ ≤ a * R := by
      rw [hn, mul_le_mul_iff_right₀ ha]
      exact hv
    rw [correctorClip, ite_eq_right hscaled, correctorClip, ite_eq_right hv, hn, smul_smul, smul_smul]
    congr 1
    rw [mul_div_mul_left _ _ ha.ne']
    ring

variable {α : Type v} [MeasurableSpace α]

theorem measurable_correctorClip {R : α → ℝ} {v : α → E}
    (hR : Measurable R) (hv : Measurable v) :
    Measurable (fun a => correctorClip (R a) (v a)) := by
  exact hv.ite (measurableSet_le hv.norm hR) ((hR.div hv.norm).smul hv)

end SqrtDiffusion.Algorithm.Execution
