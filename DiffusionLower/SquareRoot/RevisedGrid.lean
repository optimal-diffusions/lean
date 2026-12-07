import DiffusionLower.SquareRoot.Grid
import DiffusionLower.Main.Polynomial

/-!
# Literal informative-window grid of the revised manuscript

The proof at fixed positive score error, including the degenerate one-word
window, precedes the specialization to score error at least d^{-a}.
The new width includes both sqrt(d log(d/esc)) and log(d/esc).
-/

noncomputable section
namespace DiffusionLower.SquareRoot.Revised

def scale (d : ℕ) (esc : ℝ) : ℝ := Real.log (d / esc)

def width (d : ℕ) (esc Cwin : ℝ) : ℝ :=
  Cwin * (Real.sqrt ((d : ℝ) * scale d esc) + scale d esc)

def count (d : ℕ) (κ w : ℝ) : ℕ := 1 + ⌊κ * d / (4*w)⌋₊

abbrev size := DiffusionLower.SquareRoot.cloudSize

theorem count_pos (d : ℕ) (κ w : ℝ) : 0 < count d κ w := by unfold count; omega

theorem scale_ge_log_d {d : ℕ} (hd : 0 < d) {esc : ℝ} (he : 0 < esc) (he1 : esc ≤ 1) :
    Real.log d ≤ scale d esc := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold scale
  exact Real.log_le_log hdR ((le_div_iff₀ he).2 (by nlinarith))

theorem scale_pos {d : ℕ} (hd : 2 ≤ d) {esc : ℝ} (he : 0 < esc) (he1 : esc ≤ 1) :
    0 < scale d esc :=
  (Real.log_pos (by exact_mod_cast (show 1 < d by omega))).trans_le
    (scale_ge_log_d (by omega) he he1)

theorem scale_poly_upper {d : ℕ} (hd : 0 < d) {esc a : ℝ}
    (he : 0 < esc) (hpoly : (d : ℝ) ^ (-a) ≤ esc) :
    scale d esc ≤ (1+a) * Real.log d := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := Real.log_le_log (Real.rpow_pos_of_pos hdR (-a)) hpoly
  rw [Real.log_rpow hdR] at h
  rw [scale, Real.log_div hdR.ne' he.ne']
  linarith

theorem literal_size_cap {d : ℕ} {κ w : ℝ} (hκ : 0 ≤ κ) (hw : 0 < w)
    (i : Fin (count d κ w)) :
    (size w i : ℝ) ≤ Real.exp (κ*d) := by
  have hi : (i : ℕ) ≤ ⌊κ * d / (4*w)⌋₊ := by
    have := i.isLt
    unfold count at this
    omega
  have hir : (i : ℝ) ≤ κ*d/(4*w) :=
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  have hm := (le_div_iff₀ (show 0 < 4*w by positivity)).mp hir
  exact (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (by nlinarith))

theorem literal_window_unique {w I : ℝ} {d : ℕ} {κ : ℝ}
    (hw : 1 ≤ w) {i j : Fin (count d κ w)}
    (hi : |Real.log (size w i) - I| ≤ w)
    (hj : |Real.log (size w j) - I| ≤ w) : i = j := by
  apply Fin.ext
  exact DiffusionLower.SquareRoot.window_index_unique hw hi hj

theorem width_pos {d : ℕ} {esc C : ℝ}
    (hL : 0 < scale d esc) (hC : 0 < C) : 0 < width d esc C := by
  unfold width
  positivity

theorem width_has_both_reserves {d : ℕ} (hd : 0 < d) {esc C : ℝ}
    (hL : 0 < scale d esc) (hC : 1 ≤ C) :
    C * scale d esc ≤ min (width d esc C ^ 2 / d) (width d esc C) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hw : C * Real.sqrt (d * scale d esc) ≤ width d esc C := by
    dsimp [width]
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) hL.le]
  have hw2 := pow_le_pow_left₀
    (show 0 ≤ C * Real.sqrt ((d : ℝ)*scale d esc) by positivity) hw 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ)*scale d esc)] at hw2
  apply le_min
  · apply (le_div_iff₀ hdR).2
    have h := mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith)
      (show 0 ≤ (d : ℝ)*scale d esc by positivity)
    exact (by nlinarith : C * scale d esc * d ≤ C^2*(d*scale d esc)).trans hw2
  · unfold width
    gcongr
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

private theorem ratio_formula {d : ℕ} {esc C : ℝ}
    (hL : 0 < scale d esc) (hC : 0 < C) :
    let s := Real.sqrt ((d : ℝ) / scale d esc)
    (d : ℝ) / (4 * width d esc C) = s^2/(4*C*(s+1)) := by
  dsimp only
  let L := scale d esc
  let s := Real.sqrt ((d : ℝ)/L)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (d : ℝ)/L := Real.sq_sqrt (by positivity)
  have hh : Real.sqrt ((d : ℝ)*L) = s*L := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    have h := (eq_div_iff hL.ne').mp hs2
    nlinarith
  change (d : ℝ)/(4*(C*(Real.sqrt ((d : ℝ)*L)+L))) = s^2/(4*C*(s+1))
  rw [hh]
  field_simp [hL.ne', hC.ne', show s+1 ≠ 0 by positivity]
  have h := (eq_div_iff hL.ne').mp hs2
  nlinarith

/-- Exact literal grid count comparable to max(1,sqrt(d/L)), including k=1. -/
theorem count_scale_bounds {d : ℕ} {esc κ C : ℝ}
    (hL : 0 < scale d esc) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC : 1 ≤ C) :
    κ/(8*C) * max 1 (Real.sqrt (d/scale d esc)) ≤
      (count d κ (width d esc C) : ℝ) ∧
    (count d κ (width d esc C) : ℝ) ≤
      2 * max 1 (Real.sqrt (d/scale d esc)) := by
  let w := width d esc C
  let s := Real.sqrt ((d : ℝ)/scale d esc)
  have hw : 0 < w := width_pos hL (by linarith)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hnum : 0 ≤ κ*(d : ℝ)/(4*w) := by positivity
  have hlt : κ*(d : ℝ)/(4*w) < count d κ w := by
    simpa [count, Nat.cast_add, add_comm] using Nat.lt_floor_add_one (κ*(d : ℝ)/(4*w))
  have hu : (count d κ w : ℝ) ≤ κ*d/(4*w)+1 := by
    simp only [count, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hnum]
  have hr : κ*(d : ℝ)/(4*w) = κ*s^2/(4*C*(s+1)) := by
    have h := ratio_formula (d := d) (C := C) hL (by linarith)
    dsimp only at h
    rw [mul_div_assoc, h, ← mul_div_assoc]
  have hk1 : (1 : ℝ) ≤ count d κ w := by exact_mod_cast count_pos d κ w
  have hd0 : 0 < 4*C*(s+1) := by positivity
  rw [hr] at hlt hu
  constructor
  · by_cases hss : 1 ≤ s
    · rw [max_eq_right hss]
      have hh : κ/(8*C) * s ≤ κ*s^2/(4*C*(s+1)) := by
        apply (le_div_iff₀ hd0).2
        rw [show κ/(8*C)*s*(4*C*(s+1)) = κ*s*(s+1)/2 by
          field_simp [show C ≠ 0 by positivity]; ring]
        nlinarith [mul_nonneg (show 0 ≤ κ*s by positivity) (sub_nonneg.mpr hss)]
      exact hh.trans hlt.le
    · rw [max_eq_left (le_of_not_ge hss), mul_one]
      have hc : κ/(8*C) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      exact hc.trans hk1
  · have hh : κ*s^2/(4*C*(s+1)) ≤ s := by
      apply (div_le_iff₀ hd0).2
      have ha : κ*s^2 ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hκ1) (sq_nonneg s)]
      have hc : s^2 ≤ s*(4*C*(s+1)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ s*(s+1) by positivity)]
      exact ha.trans hc
    have hb : κ*s^2/(4*C*(s+1))+1 ≤ s+1 := by linarith
    have hmax : s+1 ≤ 2*max 1 s := by
      linarith [le_max_left 1 s, le_max_right 1 s]
    exact hu.trans (hb.trans hmax)

end DiffusionLower.SquareRoot.Revised
