import DiffusionLower.CurrentManuscript.TailMixtureEvents
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The explicit moderate-accuracy terminal event, including the printed J≥100 threshold. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

private theorem exp_eight_ge : (800:ℝ) ≤ Real.exp 8 := by
  have hh : (5:ℝ)/2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) hh 8
  have he : Real.exp (8:ℝ)=(Real.exp 1)^8 := by
    simpa only [Nat.cast_ofNat,mul_one] using Real.exp_nat_mul (1:ℝ) 8
  rw [he]
  norm_num at hp ⊢
  linarith

private theorem log_eight_mul_le {J : ℝ} (hJ : 100 ≤ J) : Real.log (8*J) ≤ 2*J/25 := by
  have hJ0 : 0 < J := by linarith
  have h800 : Real.log (800:ℝ) ≤ 8 := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<800) exp_eight_ge
    simpa only [Real.log_exp] using hh
  have hh := Real.log_le_sub_one_of_pos (show 0 < J/100 by positivity)
  have hlog : Real.log (8*J)=Real.log (800:ℝ)+Real.log (J/100) := by
    rw [← Real.log_mul (by norm_num : (800:ℝ) ≠ 0) (by positivity : J/100 ≠ 0)]
    congr 1
    ring
  rw [hlog]
  linarith

theorem current_tail_moderate_threshold_bounds {δ R : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hJ : 100 ≤ Real.log (R/(Real.sqrt δ/4))) :
    let J := Real.log (R/(Real.sqrt δ/4))
    let v := J*Real.sqrt δ
    (scalarObservation (tailCoreLaw (Real.sqrt δ/4) R (Real.sqrt δ/8)) δ).real (Ici v) ≤ 1/100 ∧
      (9:ℝ)/10 ≤ (scalarObservation (tailReciprocalLaw (Real.sqrt δ/4) R) δ).real (Ici v) := by
  dsimp only
  let s := Real.sqrt δ
  let a := s/4
  let J := Real.log (R/a)
  let v := J*s
  have hs : 0 < s := Real.sqrt_pos.mpr hδ
  have ha : 0 < a := by dsimp [a]; positivity
  have hJ0 : 0 < J := by dsimp [J,a,s]; linarith
  have hJ100 : 100 ≤ J := hJ
  have hv : 0 < v := by dsimp [v]; positivity
  have hvOver : v/s=J := by dsimp [v]; field_simp
  have hvEq : 2*v/a=8*J := by dsimp [v,a]; field_simp; norm_num
  have hvLog : Real.log (2*v/a) ≤ 2*J/25 := by rw [hvEq]; exact log_eight_mul_le hJ100
  have ha2v : a ≤ 2*v := by dsimp [a,v]; nlinarith [mul_nonneg hs.le (show 0 ≤ J-100 by linarith)]
  have hvR : 2*v ≤ R := by
    have hR : 0 < R := ha.trans haR
    have hh : Real.log (2*v/a) ≤ Real.log (R/a) := hvLog.trans (by change 2*J/25 ≤ J; linarith)
    exact (div_le_div_iff_of_pos_right ha).mp ((Real.log_le_log_iff (by positivity) (div_pos hR ha)).mp hh)
  have hInv : Real.exp (-8) ≤ 1/800 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos 8) (by norm_num : (0:ℝ)<800)).mpr exp_eight_ge
  have hNoise : Real.exp (-(v/s)^2/2) ≤ 1/100 := by
    rw [hvOver]
    exact (Real.exp_le_exp.mpr (by nlinarith : -J^2/2 ≤ (-8:ℝ))).trans (by linarith)
  constructor
  · apply (scalarObservation_physical_core_tail (v := v) hδ haR).trans
    change 2*Real.exp (9-4*v/s) ≤ 1/100
    rw [mul_div_assoc,hvOver]
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show 9-4*J ≤ (-8:ℝ) by linarith))
      (show (0:ℝ) ≤ 2 by norm_num)
    linarith
  · have hm : (23:ℝ)/25 ≤ Real.log (R/(2*v))/J := by
      apply (le_div_iff₀ hJ0).mpr
      have he : Real.log (R/(2*v))=J-Real.log (2*v/a) := by
        dsimp [J]
        rw [Real.log_div (ha.trans haR).ne' (by positivity),
          Real.log_div (ha.trans haR).ne' ha.ne',Real.log_div (by positivity : (2*v) ≠ 0) ha.ne']
        ring
      rw [he]
      linarith
    have hp := mul_le_mul hm (show (99:ℝ)/100 ≤ 1-Real.exp (-(v/s)^2/2) by linarith)
      (by norm_num : (0:ℝ) ≤ 99/100) (by linarith : 0 ≤ Real.log (R/(2*v))/J)
    have hh := scalarObservation_tail_lower ha haR hδ hv.le ha2v hvR
    apply le_trans _ hh
    nlinarith [hp]

end DiffusionLower.CurrentManuscript
