import DiffusionLower.CurrentManuscript.Dilation
import DiffusionLower.CurrentManuscript.SharpSpatial
import DiffusionLower.CurrentManuscript.TailInputs

/-! Preserve the exact leading 1/t coefficient under physical dilation. -/

noncomputable section
open MeasureTheory

namespace DiffusionLower.CurrentManuscript

theorem leading_one_modulus_dilate {d : ℕ} {δ C : ℝ} (hδ : 0 < δ) (s : Field d)
    (h : ∀ u, 0 < u → ∀ x y : Euc d,
      ‖s u x-s u y‖ ≤ (u⁻¹+C*(d:ℝ)/u^2)*‖x-y‖)
    {t : ℝ} (ht : 0 < t) (x y : Euc d) :
    ‖Cloud.dilateField (Real.sqrt δ) s t x-Cloud.dilateField (Real.sqrt δ) s t y‖ ≤
      (t⁻¹+C*(d:ℝ)*δ/t^2)*‖x-y‖ := by
  let l := Real.sqrt δ
  have hl : 0 < l := Real.sqrt_pos.mpr hδ
  have hls : l^2=δ := Real.sq_sqrt hδ.le
  have hh := mul_le_mul_of_nonneg_left (h (t/l^2) (div_pos ht (sq_pos_of_pos hl))
    (l⁻¹ • x) (l⁻¹ • y)) (inv_nonneg.mpr hl.le)
  rw [Cloud.dilateField,Cloud.dilateField,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl)]
  apply hh.trans_eq
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl)]
  rw [← hls]
  field_simp

theorem currentTailOracle_smooth {d : ℕ} (hd : 1 ≤ d) {δ R β : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 < β) (hβ' : β ≤ 1/4) :
    IsSmoothField d (currentTailOracle hd δ R β) :=
  RevisedPadding.isSmoothField_embeddedField hd zero_lt_one
    (currentTail_modelField_smooth (by positivity) haR (by positivity) hβ.le hβ'
      (by norm_num) (by norm_num))

theorem currentTailOracle_lipschitz {d : ℕ} (hd : 1 ≤ d) {δ R β t : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (ht : 0 < t)
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hlogβ : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) (x y : Euc d) :
    ‖currentTailOracle hd δ R β t x-currentTailOracle hd δ R β t y‖ ≤
      (129/t*(1+min (t/δ) (Real.log (R/(Real.sqrt δ/4)))))*‖x-y‖ := by
  rw [currentTailOracle_exact hd hδ haR hβ hβ' ht x,currentTailOracle_exact hd hδ haR hβ hβ' ht y]
  exact currentTailPrior_score_lipschitz hd hδ haR ht hJ hβ hβ' hlogβ
    (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 2) x y

theorem currentTailOracle_lipschitz_unrestricted {d : ℕ} (hd : 1 ≤ d) {δ R β t : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (ht : 0 < t)
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hlogβ : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) (x y : Euc d) :
    ‖currentTailOracle hd δ R β t x-currentTailOracle hd δ R β t y‖ ≤
      (129/t+129/δ)*‖x-y‖ := by
  apply (currentTailOracle_lipschitz hd hδ haR ht hJ hβ hβ' hlogβ x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ 129/t*(1+t/δ) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) (by positivity)
    _ = _ := by field_simp

end DiffusionLower.CurrentManuscript
