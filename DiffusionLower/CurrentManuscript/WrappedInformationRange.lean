import DiffusionLower.Revision20261203.PreprocessingWrappedVisibilityScale

/-! The actual one-coordinate information range is strictly positive. -/

noncomputable section
open Real
open scoped NNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem wrappedScalarLower_lt_upper {ell : ℝ} (hL : 0<ell) {s : ℝ≥0} (hs : 0<s) :
    wrappedScalarLower ell s<wrappedScalarUpper ell s := by
  have he : exp (-ell^2/(2*(s:ℝ)))≤1 := by
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ell)) (by positivity)
  have hh := mul_le_mul_of_nonneg_left he (show 0≤ell*(sqrt (2*Real.pi*(s:ℝ)))⁻¹ by positivity)
  unfold wrappedScalarLower wrappedScalarUpper
  have hr : 0≤ell*(sqrt (2*Real.pi*(s:ℝ)))⁻¹ := by positivity
  nlinarith

theorem wrapped_information_range_pos {ell : ℝ} (hL : 0<ell) {s : ℝ≥0} (hs : 0<s) :
    0<log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s) := by
  exact sub_pos.mpr (log_lt_log (wrappedScalarLower_pos hL hs) (wrappedScalarLower_lt_upper hL hs))

theorem wrapped_information_variance_pos {ell : ℝ} (hL : 0<ell) {s : ℝ≥0} (hs : 0<s) :
    0<(((‖log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)‖₊/2)^2:ℝ≥0):ℝ) := by
  have hh := wrapped_information_range_pos hL hs
  simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hh]
  positivity

end DiffusionLower.CurrentManuscript
