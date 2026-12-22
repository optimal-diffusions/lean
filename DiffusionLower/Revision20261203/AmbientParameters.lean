import DiffusionLower.Revision20261203.CompactParameters

/-! The untruncated logarithmic span of Theorem 4.4, distinguished from
the min(k,L) budget in Lemma 5.2. -/

open Real

namespace DiffusionLower.Revision20261203

theorem ambient_parameters_calibrated {d δ β : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) (hβmax : β ≤ exp (-64)) :
    let l := log (1/β)
    let L := log (d/(δ*β))
    let r := 4*sqrt δ*l
    let R := sqrt (d/(2*β))
    let J := log (R/r)
    let b := β/J
    64 ≤ l ∧ l ≤ L ∧ 0 < r ∧ r < R ∧ 1 ≤ J ∧ L/4 ≤ J ∧ J ≤ L/2 ∧
    0 < b ∧ b*J = β ∧ b*R^2 ≤ d/2 := by
  let l := log (1/β)
  let L := log (d/(δ*β))
  let r := 4*sqrt δ*l
  let R := sqrt (d/(2*β))
  let J := log (R/r)
  let b := β/J
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hβLog := log_le_log hβ hβmax
  rw [log_exp] at hβLog
  have hl : 64 ≤ l := by unfold l; rw [one_div, log_inv]; linarith
  have hl0 : 0 < l := by linarith
  have hs : 0 < sqrt δ := sqrt_pos.mpr hδ
  have hr0 : 0 < r := by unfold r; positivity
  have hR0 : 0 < R := by unfold R; positivity
  have hL : l ≤ L := by
    apply log_le_log (by positivity)
    apply (le_div_iff₀ (mul_pos hδ hβ)).2
    have hE : 1/β*(δ*β)=δ := by field_simp
    rw [hE]
    exact hδ1.trans hd
  have hL0 : 0 < L := hl0.trans_le hL
  have hJform : J = L/2-log l-log 4-log 2/2 := by
    unfold J R r L
    rw [log_div hR0.ne' hr0.ne',
      log_sqrt (show 0 ≤ d/(2*β) by positivity),
      log_mul (show 4*sqrt δ ≠ 0 by positivity) hl0.ne',
      log_mul (by norm_num : (4:ℝ) ≠ 0) hs.ne', log_sqrt hδ.le,
      log_div hd0.ne' (show 2*β ≠ 0 by positivity),
      log_mul (by norm_num : (2:ℝ) ≠ 0) hβ.ne',
      log_div hd0.ne' (mul_pos hδ hβ).ne',
      log_mul hδ.ne' hβ.ne']
    ring
  have hlog2 : log (2:ℝ) ≤ 1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hlog4 : log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith
  have hlog16 : log (16:ℝ) ≤ 4 := by
    rw [show (16:ℝ)=4*4 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith
  have hlogl : log l ≤ l/8 := by
    have H := log_le_sub_one_of_pos (show 0 < l/16 by positivity)
    rw [log_div hl0.ne' (by norm_num)] at H
    linarith
  have hJlower : L/4 ≤ J := by linarith
  have hJupper : J ≤ L/2 := by
    linarith [log_nonneg (show 1 ≤ l by linarith), log_nonneg (by norm_num : (1:ℝ) ≤ 4),
      log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ1
  have hrR : r < R := by
    have hQuot := (log_pos_iff (div_pos hR0 hr0).le).1 hJ0
    simpa only [one_mul] using (lt_div_iff₀ hr0).1 hQuot
  have hb0 : 0 < b := div_pos hβ hJ0
  have hbLe : b ≤ β := (div_le_iff₀ hJ0).2 (by nlinarith)
  have hR2 : R^2 = d/(2*β) := sq_sqrt (by positivity)
  have hm : b*R^2 ≤ d/2 := by
    calc
      _ ≤ β*R^2 := mul_le_mul_of_nonneg_right hbLe (sq_nonneg _)
      _ = _ := by rw [hR2]; field_simp
  exact ⟨hl,hL,hr0,hrR,hJ1,hJlower,hJupper,hb0,div_mul_cancel₀ β hJ0.ne',hm⟩

end DiffusionLower.Revision20261203
