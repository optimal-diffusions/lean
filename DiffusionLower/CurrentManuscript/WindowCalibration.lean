import DiffusionLower.CurrentManuscript.OffWindowSum

/-! Absolute window calibration for the sharpened square-root construction.
The scale is log(e/esc), with no ambient dimension inside the logarithm.
-/

noncomputable section
namespace DiffusionLower.CurrentManuscript

def currentScoreLog (esc : ℝ) : ℝ := 1 - Real.log esc

def currentWindowWidth (d : ℕ) (esc : ℝ) : ℝ :=
  512 * (Real.sqrt ((d : ℝ) * currentScoreLog esc) + currentScoreLog esc)

theorem currentScoreLog_eq (esc : ℝ) (he : 0 < esc) :
    currentScoreLog esc = Real.log (Real.exp 1 / esc) := by
  rw [Real.log_div (Real.exp_pos _).ne' he.ne', Real.log_exp]
  rfl

theorem current_window_reserves {d : ℕ} (hd : 1 ≤ d) {esc : ℝ}
    (he : 0 < esc) (he1 : esc ≤ 1) :
    let L := currentScoreLog esc
    let w := currentWindowWidth d esc
    1 ≤ L ∧ 0 < w ∧ |Real.log (esc / Real.sqrt d)| ≤ w / 4 ∧
      256 * L ≤ min ((w / 2) ^ 2 / (d : ℝ)) (w / 2) ∧ 128 * L ≤ w / 4 := by
  dsimp only
  let L := currentScoreLog esc
  let w := currentWindowWidth d esc
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : Real.log esc ≤ 0 := Real.log_nonpos he.le he1
  have hL : 1 ≤ L := by dsimp only [L, currentScoreLog]; linarith
  have hL0 : 0 < L := by linarith
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
  have hs1 : 1 ≤ Real.sqrt (d : ℝ) := by
    simpa using Real.sqrt_le_sqrt hdR
  have hS0 : 0 ≤ Real.sqrt ((d : ℝ) * L) := Real.sqrt_nonneg _
  have hS2 := Real.sq_sqrt (show 0 ≤ (d : ℝ) * L by positivity)
  have hw : 0 < w := by dsimp only [w, currentWindowWidth]; positivity
  have hwidth : w = 512 * (Real.sqrt ((d : ℝ) * L) + L) := rfl
  have hlogd : 0 ≤ Real.log (Real.sqrt (d : ℝ)) := Real.log_nonneg hs1
  have hlogd' : Real.log (Real.sqrt (d : ℝ)) ≤ Real.sqrt (d : ℝ) :=
    (Real.log_le_sub_one_of_pos hs).trans (by linarith)
  have hsS : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) * L) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hshift : |Real.log (esc / Real.sqrt d)| ≤ w / 4 := by
    rw [Real.log_div he.ne' hs.ne', abs_of_nonpos (by linarith)]
    rw [hwidth]
    have hlogeq : -Real.log esc = L - 1 := by dsimp only [L, currentScoreLog]; ring
    nlinarith
  have hmin : 256 * L ≤ min ((w / 2) ^ 2 / (d : ℝ)) (w / 2) := by
    apply le_min
    · apply (le_div_iff₀ hd0).2
      have hwS : 256 * Real.sqrt ((d : ℝ) * L) ≤ w / 2 := by rw [hwidth]; linarith
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 256 * Real.sqrt ((d : ℝ) * L)) hwS 2
      rw [mul_pow, hS2] at hsq
      nlinarith [mul_nonneg hd0.le hL0.le]
    · rw [hwidth]
      linarith
  refine ⟨hL, hw, hshift, hmin, ?_⟩
  change 128 * L ≤ w / 4
  rw [hwidth]
  linarith

theorem current_window_tail_reserves {d : ℕ} (hd : 1 ≤ d) {esc : ℝ}
    (he : 0 < esc) (he1 : esc ≤ 1) :
    let w := currentWindowWidth d esc
    2 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (d : ℝ)) (w / 2)) ≤ esc ^ 2 / 16 ∧
      Real.exp (-w / 4) ≤ esc / 16 := by
  dsimp only
  let L := currentScoreLog esc
  let w := currentWindowWidth d esc
  let z := Real.exp (-L)
  obtain ⟨hL, _, _, hmin, hw⟩ := current_window_reserves hd he he1
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hexp1 : 2 ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
    exact h
  have hzhalf : z ≤ 1 / 2 := by
    calc
      z ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.exp 1 := by simp only [Real.exp_neg, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hexp1
  have hzesc : z ≤ esc := by
    have hz : z = esc / Real.exp 1 := by
      dsimp only [z, L, currentScoreLog]
      rw [neg_sub, Real.exp_sub, Real.exp_log he]
    rw [hz]
    exact div_le_self he.le (by linarith)
  have hz2 : z ^ 2 ≤ esc ^ 2 := pow_le_pow_left₀ hz0 hzesc 2
  have hz4 : z ^ 4 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hz0 hzhalf 4
    norm_num at h ⊢
    exact h
  have hz6 : z ^ 6 ≤ 1 / 64 := by
    have h := pow_le_pow_left₀ hz0 hzhalf 6
    norm_num at h ⊢
    exact h
  have htail : 2 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (d : ℝ)) (w / 2)) ≤
      2 * z ^ 8 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have heq : z ^ 8 = Real.exp (-8 * L) := by
      dsimp only [z]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [heq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsmall : Real.exp (-w / 4) ≤ z ^ 5 := by
    have heq : z ^ 5 = Real.exp (-5 * L) := by
      dsimp only [z]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [heq]
    exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · apply htail.trans
    have hm := mul_le_mul_of_nonneg_left hz6 (sq_nonneg z)
    have heq : z ^ 2 * z ^ 6 = z ^ 8 := by ring
    rw [heq] at hm
    nlinarith [sq_nonneg esc]
  · apply hsmall.trans
    have hm := mul_le_mul_of_nonneg_left hz4 hz0
    have heq : z * z ^ 4 = z ^ 5 := by ring
    rw [heq] at hm
    nlinarith

/-- Numerical reduction of the actual off-window expression. -/
theorem off_window_expression_le {d esc P e : ℝ} (hd : 1 ≤ d)
    (he : 0 < esc) (he1 : esc ≤ 1) (_hP0 : 0 ≤ P) (_he0 : 0 ≤ e)
    (hP : P ≤ esc ^ 2 / 16) (heSmall : e ≤ esc / 16) :
    let ξ := esc / Real.sqrt d
    (1 / ξ) * (4 * P + 4 * e) +
      (8 * ξ / esc ^ 2) * (4 * Real.sqrt (d ^ 2 + 4 * d) * Real.sqrt P + 4 * e * d) ≤
      33 * Real.sqrt d := by
  dsimp only
  have hd0 : 0 < d := by linarith
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hs2 := Real.sq_sqrt hd0.le
  have hfour : Real.sqrt (d ^ 2 + 4 * d) ≤ 3 * d := by
    have hh : d ^ 2 + 4 * d ≤ (3 * d) ^ 2 := by nlinarith
    have h := Real.sqrt_le_sqrt hh
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 3 * d)] at h
  have hroot : Real.sqrt P ≤ esc / 4 := by
    have hh : P ≤ (esc / 4) ^ 2 := by nlinarith
    have h := Real.sqrt_le_sqrt hh
    rwa [Real.sqrt_sq (by positivity : 0 ≤ esc / 4)] at h
  have hU : 4 * P + 4 * e ≤ esc := by nlinarith
  have hV : 4 * Real.sqrt (d ^ 2 + 4 * d) * Real.sqrt P + 4 * e * d ≤ 4 * d * esc := by
    have hh := mul_le_mul hfour hroot (Real.sqrt_nonneg P) (by positivity : 0 ≤ 3 * d)
    have he' := mul_le_mul_of_nonneg_right heSmall hd0.le
    nlinarith
  calc
    _ ≤ (1 / (esc / Real.sqrt d)) * esc + (8 * (esc / Real.sqrt d) / esc ^ 2) * (4 * d * esc) :=
      add_le_add (mul_le_mul_of_nonneg_left hU (by positivity))
        (mul_le_mul_of_nonneg_left hV (by positivity))
    _ = 33 * Real.sqrt d := by
      field_simp [he.ne', hs.ne']
      nlinarith

open MeasureTheory
open scoped BigOperators

/-- The sharpened Appendix O off-window estimate for the literal oracle and
the actual independent codebooks: its constant is independent of dimension,
score tolerance, query variance, query point and number of candidate sizes. -/
theorem calibrated_actual_off_window_sum {d N : ℕ} (hd : 1 ≤ d)
    {t esc : ℝ} (ht : 0 < t) (he : 0 < esc) (he1 : esc ≤ 1) (x : Euc d)
    (s : Finset ℕ) (hs : s ⊆ Finset.range N)
    (hout : ∀ j ∈ s, currentWindowWidth d esc < |j * Real.log 2 -
      ∫ y, Cloud.Revised.information d t x y ∂Cloud.Revised.posterior d t x|) :
    (∑ j ∈ s, dyadicReplyProbability d esc t x j) ≤ 33 * Real.sqrt d := by
  let w := currentWindowWidth d esc
  let ξ := esc / Real.sqrt d
  let P := 2 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (d : ℝ)) (w / 2))
  let e := Real.exp (-w / 4)
  have hres := current_window_reserves hd he he1
  have htail := current_window_tail_reserves hd he he1
  have hξ : 0 < ξ := by dsimp only [ξ]; positivity
  have hsmall : P ≤ esc ^ 2 / 8 := htail.1.trans (by nlinarith [sq_nonneg esc])
  have hsum := actual_off_window_sum hd ht he hξ hres.2.1 x s hs hres.2.2.1 hout hsmall
  have hn : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnumeric := off_window_expression_le hn he he1
    (by positivity : 0 ≤ P) (by positivity : 0 ≤ e) htail.1 htail.2
  apply hsum.trans
  convert hnumeric using 1
  dsimp only [P, e, ξ]
  ring

end DiffusionLower.CurrentManuscript
