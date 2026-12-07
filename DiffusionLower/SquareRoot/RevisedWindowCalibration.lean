import DiffusionLower.SquareRoot.RevisedOffWindow
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Absolute cutoff-free numerical choice in the actual revised off-window bound. -/

noncomputable section
open MeasureTheory

namespace DiffusionLower.SquareRoot.Revised

def windowConstant : ℝ := 9216

theorem publicWidth_reserves {m : ℕ} (hm : 4 ≤ m) {esc : ℝ}
    (he : 0 < esc) (he1 : esc ≤ 1) :
    let L := scale m esc
    let w := width m esc windowConstant
    1 ≤ w ∧ 64*L ≤ w ∧ 288*(32*L) ≤ min (w^2/m) w := by
  dsimp only
  have hL := scale_pos (show 2 ≤ m by omega) he he1
  have h := width_has_both_reserves (C := windowConstant) (show 0 < m by omega)
    hL (by norm_num [windowConstant])
  have hw := le_trans h (min_le_right _ _)
  have hmR : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hL₀ : Real.log 4 ≤ scale m esc :=
    (Real.log_le_log (by norm_num) hmR).trans (scale_ge_log_d (by omega) he he1)
  have hl4 : (1:ℝ) ≤ Real.log 4 := by
    have := Real.exp_one_lt_d9
    exact (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)).2 (by norm_num at this ⊢; linarith)
  change 9216*scale m esc ≤ width m esc windowConstant at hw
  change 9216*scale m esc ≤ min (width m esc windowConstant^2/m) (width m esc windowConstant) at h
  refine ⟨by linarith, by linarith, ?_⟩
  linarith only [h]

theorem outsideTail_exponential {m : ℕ} (hm : 4 ≤ m) {esc : ℝ}
    (he : 0 < esc) (he1 : esc ≤ 1) :
    outsideTail m (width m esc windowConstant) ≤ 2*Real.exp (-32*scale m esc) := by
  let L := scale m esc
  let w := width m esc windowConstant
  have h := (publicWidth_reserves hm he he1).2.2
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hb : 288*(32*L) ≤ min (w^2/m) w := h
  have hL : 0 ≤ L := (scale_pos (show 2 ≤ m by omega) he he1).le
  have h₁ := hb.trans (min_le_left _ _)
  have h₂ := hb.trans (min_le_right _ _)
  have h3 : 32*(32*L) ≤ min ((w/3)^2/(m:ℝ)) (w/3) := by
    apply le_min
    · rw [show (w/3)^2/(m:ℝ) = (w^2/(m:ℝ))/9 by ring]
      linarith
    · linarith
  unfold outsideTail
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  change -((1:ℝ)/32) * min ((w/3)^2/(m:ℝ)) (w/3) ≤ -32*L
  linarith

/-- Both tails from the actual conditional iid cutoff estimates spend only d⁻². -/
theorem numerical_offWindow {m : ℕ} (hm : 4 ≤ m) {esc t : ℝ}
    (he : 0 < esc) (he1 : esc ≤ 1) (ht : (1:ℝ)/2 < t) :
    let w := width m esc windowConstant
    Real.exp (-w/2) + outsideTail m w/(esc^2*t/(16*(m:ℝ))) ≤ ((m:ℝ)^2)⁻¹ ∧
    (Real.exp (-w/4)+2*Real.sqrt (outsideTail m w))/(esc^2*t/(16*(m:ℝ))) ≤ ((m:ℝ)^2)⁻¹ := by
  dsimp only
  let L := scale m esc
  let w := width m esc windowConstant
  let b := esc^2*t/(16*(m:ℝ))
  let z := Real.exp (-16*L)
  let y := Real.exp L
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hy : y = (m:ℝ)/esc := Real.exp_log (by positivity)
  have hy4 : (4:ℝ) ≤ y := by
    rw [hy]
    calc
      _ ≤ (m:ℝ) := by exact_mod_cast hm
      _ ≤ _ := (le_div_iff₀ he).2 (by nlinarith)
  have hmy : (m:ℝ) ≤ y := by rw [hy]; exact (le_div_iff₀ he).2 (by nlinarith)
  have hy1 : (1:ℝ) ≤ y := by linarith
  have hy0 : 0 < y := by positivity
  have ht0 : 0 < t := by linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hL := scale_pos (show 2 ≤ m by omega) he he1
  have hW : 64*L ≤ w := (publicWidth_reserves hm he he1).2.1
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by
    dsimp [z]
    simpa using Real.exp_le_exp.mpr (show -16*L ≤ 0 by linarith)
  have hzea : z^2 = Real.exp (-32*L) := by
    dsimp [z]
    rw [← Real.exp_nat_mul (-16*L) 2]
    norm_num
    ring_nf
  have hzy : z*y^16=1 := by
    dsimp [z,y]
    rw [← Real.exp_nat_mul L 16, ← Real.exp_add]
    norm_num
  have hbInv : b⁻¹ ≤ 32*y^2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hb).2
    simp only [b,hy]
    field_simp [he.ne',hm0.ne']
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [mul_nonneg hm0.le (show 0 ≤ 2*t-1 by linarith),
      mul_nonneg (show 0 ≤ (m:ℝ)*t by positivity) (sub_nonneg.mpr hm1)]
  have he1' : Real.exp (-w/2) ≤ z :=
    Real.exp_le_exp.mpr (by linarith)
  have he2' : Real.exp (-w/4) ≤ z :=
    Real.exp_le_exp.mpr (by linarith)
  have htail : outsideTail m w ≤ 2*z^2 := by
    rw [hzea]; exact outsideTail_exponential hm he he1
  have htail' : outsideTail m w ≤ 2*z := htail.trans (by nlinarith)
  have hsqrt : Real.sqrt (outsideTail m w) ≤ 2*z := by
    have ha : outsideTail m w ≤ (2*z)^2 := htail.trans (by nlinarith [sq_nonneg z])
    have hh := Real.sqrt_le_sqrt ha
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 2*z)] at hh
  have hlast : 160*z*y^2 ≤ ((m:ℝ)^2)⁻¹ := by
    have hdPow := pow_le_pow_left₀ (show 0 ≤ (4:ℝ) by norm_num) hy4 12
    have hsmall : (160:ℝ) ≤ y^12 := by norm_num at hdPow; linarith
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    calc
      _ ≤ 160*z*y^2*y^2 := by gcongr
      _ ≤ y^12*z*y^2*y^2 := by gcongr
      _ = 1 := by rw [← hzy]; ring
  change Real.exp (-w/2)+outsideTail m w/b ≤ _ ∧
    (Real.exp (-w/4)+2*Real.sqrt (outsideTail m w))/b ≤ _
  simp only [div_eq_mul_inv]
  constructor
  · apply le_trans _ hlast
    calc
      _ ≤ z+(2*z)*(32*y^2) :=
        add_le_add he1' (mul_le_mul htail' hbInv (by positivity) (by positivity))
      _ ≤ 160*z*y^2 := by nlinarith [mul_nonneg hz0.le (show 0 ≤ y^2 - 1 by nlinarith)]
  · apply le_trans _ hlast
    calc
      _ ≤ (z+2*(2*z))*(32*y^2) := by
        exact mul_le_mul (add_le_add he2' (mul_le_mul_of_nonneg_left hsqrt (by norm_num))) hbInv
          (by positivity) (by positivity)
      _ = _ := by ring

end DiffusionLower.SquareRoot.Revised
