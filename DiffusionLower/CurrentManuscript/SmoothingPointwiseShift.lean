import DiffusionLower.CurrentManuscript.SmoothingScoreShift
import DiffusionLower.CurrentManuscript.Classes

/-! Variance-one smoothing turns the auxiliary positive-variance construction into literal all-time promises. -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace DiffusionLower.CurrentManuscript

def oneShiftField {d : ℕ} (f : Field d) : Field d := fun t x => f (1+t) x

theorem oneShiftField_measurable {d : ℕ} (f : Field d) (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (oneShiftField f)) :=
  hf.comp (by fun_prop : Measurable (fun q : ℝ × Euc d => (1+q.1,q.2)))

theorem oneShiftField_smooth {d : ℕ} (f : Field d) (hf : IsSmoothField d f) :
    IsSmoothField d (oneShiftField f) := by
  change ContDiffOn ℝ ∞ ((fun q : ℝ × Euc d => f q.1 q.2) ∘ (fun q => (1+q.1,q.2))) (positiveTime d)
  apply hf.comp (by fun_prop : ContDiffOn ℝ ∞ (fun q : ℝ × Euc d => (1+q.1,q.2)) (positiveTime d))
  intro q hq
  change 0<1+q.1
  change 0<q.1 at hq
  linarith

theorem oneShiftField_pointwise {d : ℕ} (P : Measure (Euc d)) [IsProbabilityMeasure P]
    (f : Field d) {esc : ℝ}
    (h : ∀s,1≤s → ∀x,sqrt s*‖f s x-exactScore P s x‖≤esc) :
    ∀t,0<t → ∀x,sqrt t*‖oneShiftField f t x-exactScore (smoothed P 1) t x‖≤esc := by
  intro t ht x
  rw [exactScore_smoothed P zero_le_one ht]
  apply (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (show t≤1+t by linarith)) (norm_nonneg _)).trans
  exact h (1+t) (by linarith) x

theorem oneShiftField_spatial {d : ℕ} (f : Field d) {K : ℝ} (hK : 0≤K)
    (h : ∀s,1≤s → ∀x y,‖f s x-f s y‖≤(s⁻¹+K/s^2)*‖x-y‖) :
    ∀t,0<t → ∀x y,‖oneShiftField f t x-oneShiftField f t y‖≤(t⁻¹+K/t^2)*‖x-y‖ := by
  intro t ht x y
  apply (h (1+t) (by linarith) x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h1 : (1+t)⁻¹≤t⁻¹ := (inv_le_inv₀ (by linarith : 0<1+t) ht).mpr (by linarith)
  have h2 : K/(1+t)^2≤K/t^2 := div_le_div_of_nonneg_left hK (sq_pos_of_pos ht) (by nlinarith)
  exact add_le_add h1 h2

end DiffusionLower.CurrentManuscript
