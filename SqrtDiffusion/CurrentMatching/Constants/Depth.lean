import SqrtDiffusion.CurrentMatching.Constants.Calibration
import SqrtDiffusion.CurrentUpper.SourceGridBadUnion

/-! The literal grid depth has both the printed installed-log bound and the
sharper base-log bound required to recover the unit score coefficient. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion

theorem log_dimension_base {D C L : ℝ} (hD : 1≤D) (hC : 1≤C) (hL : (1/2:ℝ)≤L)
    (hGrowth : D≤(1+C)*Real.exp L) : Real.log D≤(3+2*Real.log C)*L := by
  have hC0 : 0<C := zero_lt_one.trans_le hC
  have hlogC : 0≤Real.log C := Real.log_nonneg hC
  have hDC : D≤(2*C)*Real.exp L := hGrowth.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  have H := Real.log_le_log (zero_lt_one.trans_le hD) hDC
  rw [Real.log_mul (by positivity : 2*C≠0) (Real.exp_pos _).ne',
    Real.log_mul (by norm_num : (2:ℝ)≠0) hC0.ne', Real.log_exp] at H
  have hlog2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hLC := mul_le_mul_of_nonneg_left hL hlogC
  nlinarith only [H,hlog2,hL,hLC]

theorem sharp_depth_base {J : ℕ} {D C L : ℝ} (hD : 1≤D) (hC : 1≤C)
    (hL : (1/2:ℝ)≤L) (hGrowth : D≤(1+C)*Real.exp L)
    (hJ : (J:ℝ)≤Real.logb 2 (2*Real.sqrt D)) :
    (J:ℝ)+1≤9*(1+Real.log C)*L := by
  have hlogC : 0≤Real.log C := Real.log_nonneg hC
  have he : 1≤(3+2*Real.log C)*L := by nlinarith only [hL,hlogC,mul_nonneg hlogC (by linarith only [hL] : 0≤L)]
  have H := native_dyadic_depth_reserve hD he (log_dimension_base hD hC hL hGrowth) hJ
  have hLC : 0≤Real.log C*L := mul_nonneg hlogC (by linarith only [hL])
  nlinarith only [H,hLC]

theorem installed_depth {J : ℕ} {D ell Csp : ℝ} (hD : 1≤D) (he : 2≤ell)
    (hsp : 4≤Csp) (hlog : Real.log D≤2*(ell/Csp))
    (hJ : (J:ℝ)≤Real.logb 2 (2*Real.sqrt D)) : (J:ℝ)≤ell := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1/2:ℝ)≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogD : 0≤Real.log D := Real.log_nonneg hD
  have hRoot : 0<Real.sqrt D := Real.sqrt_pos.mpr (zero_lt_one.trans_le hD)
  have hBound : Real.logb 2 (2*Real.sqrt D)≤1+Real.log D := by
    unfold Real.logb
    apply (div_le_iff₀ hlog2).mpr
    rw [Real.log_mul (by norm_num) hRoot.ne', Real.log_sqrt (zero_le_one.trans hD)]
    nlinarith only [mul_le_mul_of_nonneg_right hhalf hlogD]
  have hsp0 : 0<Csp := by linarith only [hsp]
  have hsmall : 2*(ell/Csp)≤ell/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have H : 4*ell/Csp≤ell := (div_le_iff₀ hsp0).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hsp (by linarith only [he] : 0≤ell)])
    convert H using 1
    ring
  linarith only [hJ.trans hBound,hlog,hsmall,he]

end SqrtDiffusion.CurrentMatching.Constants
