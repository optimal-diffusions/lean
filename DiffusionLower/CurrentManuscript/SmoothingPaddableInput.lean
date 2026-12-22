import DiffusionLower.CurrentManuscript.SmoothingMoment
import DiffusionLower.CurrentManuscript.SmoothingPointwiseShift
import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingPointwise

/-! All-positive promises for an arbitrary variance-one smoothed active prior. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 900000

theorem smoothing_paddable_input {a d : ℕ} (P : Measure (Euc a)) [IsProbabilityMeasure P]
    (f : Field a) {esc K B M : ℝ} (he : 0<esc) (hK : 0≤K) (hd : 1≤d)
    (hB : B≤d) (hM : 0≤M)
    (hMoment : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂P)≤ENNReal.ofReal M)
    (hBudget : 2*M+4*log 2*a≤d)
    (hMeas : Measurable f.onQueries) (hSmooth : IsSmoothField a f)
    (hAcc : ∀t,1≤t → ∀x,sqrt t*‖f t x-exactScore P t x‖≤esc)
    (hLip : ∀t,1≤t → ∀x y,
      ‖exactScore P t x-exactScore P t y‖≤(t⁻¹+K*B/t^2)*‖x-y‖ ∧
      ‖f t x-f t y‖≤(t⁻¹+K*B/t^2)*‖x-y‖) :
    ∃ J : OriginalPaddableUnitInput a d esc,
      J.prior=smoothed P 1 ∧ J.field=oneShiftField f ∧
      J∈originalPaddableUnitClass a d esc (1+K) ∧
      (∀t,0<t → ∀x,sqrt t*‖J.field t x-exactScore J.prior t x‖≤esc) ∧
      ∀t,0<t → ∀x y,
        ‖exactScore J.prior t x-exactScore J.prior t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖ ∧
        ‖J.field t x-J.field t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖ := by
  let _ : IsProbabilityMeasure (smoothed P 1) := isProbabilityMeasure_smoothed _ _
  have hPoint := oneShiftField_pointwise P f hAcc
  have hMoment' : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂smoothed P 1)≤(d:ℝ≥0∞) :=
    (smoothed_one_moment_bound P hM hMoment).trans
      ((ENNReal.ofReal_le_ofReal hBudget).trans_eq (ENNReal.ofReal_natCast d))
  let J := OriginalPaddableUnitInput.ofPointwise (smoothed P 1) (oneShiftField f) hMoment'
    (oneShiftField_measurable f hMeas) he.le (fun t ht => hPoint t (zero_lt_one.trans_le ht))
  have hSmooth' : IsSmoothField a J.field := oneShiftField_smooth f hSmooth
  have hAllLip : ∀t,0<t → ∀x y,
      ‖exactScore J.prior t x-exactScore J.prior t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖ ∧
      ‖J.field t x-J.field t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖ := by
    intro t ht x y
    have ht1 : 1≤1+t := by linarith
    have hL := hLip (1+t) ht1 x y
    have hC : (1+t)⁻¹+K*B/(1+t)^2≤t⁻¹+K*d/t^2 := by
      have h1 : (1+t)⁻¹≤t⁻¹ := (inv_le_inv₀ (by linarith : 0<1+t) ht).mpr (by linarith)
      have h2 : K*B/(1+t)^2≤K*d/(1+t)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hK) (sq_nonneg _)
      have h3 : K*d/(1+t)^2≤K*d/t^2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht) (by nlinarith)
      exact add_le_add h1 (h2.trans h3)
    have hBound := mul_le_mul_of_nonneg_right hC (norm_nonneg (x-y))
    constructor
    · change ‖exactScore (smoothed P 1) t x-exactScore (smoothed P 1) t y‖≤_
      rw [exactScore_smoothed P zero_le_one ht]
      exact hL.1.trans hBound
    · exact hL.2.trans hBound
  refine ⟨J,rfl,rfl,⟨hSmooth',?_,?_⟩,hPoint,hAllLip⟩
  · intro t ht x y
    have hh := (hAllLip t (zero_lt_one.trans_le ht) x y).2
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hdR : (1:ℝ)≤d := by exact_mod_cast hd
    have hInv : t⁻¹≤1 := inv_le_one_of_one_le₀ ht
    have hD := div_le_self (show 0≤K*d by positivity) (one_le_pow₀ ht (n:=2))
    nlinarith
  · intro t ht x y
    have hh := (hAllLip t (zero_lt_one.trans_le ht) x y).1
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hdR : (1:ℝ)≤d := by exact_mod_cast hd
    have hInv : t⁻¹≤1 := inv_le_one_of_one_le₀ ht
    have hD := div_le_self (show 0≤K*d by positivity) (one_le_pow₀ ht (n:=2))
    nlinarith

end DiffusionLower.CurrentManuscript
