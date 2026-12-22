import DiffusionLower.Revision20261203.PreprocessingWrappedSizes

/-! Rounded log-size count and its square-root rate, independently of
the remaining probabilistic and adaptive-oracle calibration. -/

open Real
namespace DiffusionLower.Revision20261203
noncomputable section

def wrappedSizeCount (base w : ℝ) : ℕ := max 1 ⌊base/(10*w)⌋₊

theorem wrappedSizeCount_pos (base w : ℝ) : 0 < wrappedSizeCount base w :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem wrappedSizeCount_lower {base w : ℝ} (_hb : 0 ≤ base) (_hw : 0 < w) :
    base/(20*w) ≤ (wrappedSizeCount base w : ℝ) := by
  let y := base/(10*w)
  have hyEq : base/(20*w)=y/2 := by unfold y; ring
  rw [hyEq]
  by_cases h : y ≤ 2
  · calc
      _ ≤ (1:ℝ) := by linarith
      _ ≤ _ := by
        exact_mod_cast (le_max_left 1 ⌊y⌋₊)
  · have hy := Nat.lt_floor_add_one y
    have hLo : y/2 ≤ (⌊y⌋₊:ℝ) := by linarith
    exact hLo.trans (by exact_mod_cast (le_max_right 1 ⌊y⌋₊))

theorem wrapped_rounded_size_within_public_range {base w : ℝ} (hb : 1 ≤ base) (hw : 1 ≤ w)
    (i : Fin (wrappedSizeCount base w)) :
    base ≤ log (wrappedRoundedSize base w i) ∧ log (wrappedRoundedSize base w i) ≤ 2*base := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hLow := (wrapped_rounded_log_size (by linarith : 0≤base) hw0.le i).2.1
  have hHigh := (wrapped_rounded_log_size (by linarith : 0≤base) hw0.le i).2.2
  refine ⟨?_,?_⟩
  · exact (le_add_of_nonneg_right (by positivity : 0≤5*w*(i:ℕ))).trans hLow
  · by_cases hz : (i:ℕ)=0
    · simp only [hz,Nat.cast_zero,mul_zero,add_zero] at hHigh
      linarith
    · have hiN : (i:ℕ) < max 1 ⌊base/(10*w)⌋₊ := i.isLt
      have hi : (i:ℕ) < ⌊base/(10*w)⌋₊ := by
        rw [lt_max_iff] at hiN
        exact hiN.resolve_left (by omega)
      have hf : (⌊base/(10*w)⌋₊:ℝ) ≤ base/(10*w) := Nat.floor_le (by positivity : 0≤base/(10*w))
      have hiR : (i:ℕ) ≤ base/(10*w) := ((Nat.cast_lt.2 hi : (i:ℕ)<(⌊base/(10*w)⌋₊:ℝ)).le).trans hf
      have hProd : 5*w*(i:ℕ) ≤ base/2 := by
        have Q := (le_div_iff₀ (by positivity : 0<10*w)).1 hiR
        linarith
      have hB2 : base/2+1 ≤ base := by
        by_contra! hN
        have hf' : (1:ℝ) ≤ (i:ℕ) := by exact_mod_cast (by omega : 1≤(i:ℕ))
        have hFloorR : (i:ℕ)+(1:ℝ) ≤ base/(10*w) :=
          ((by exact_mod_cast hi : (i:ℕ)+(1:ℝ) ≤ (⌊base/(10*w)⌋₊:ℝ))).trans hf
        have hBig := (le_div_iff₀ (by positivity : 0<10*w)).1 hFloorR
        nlinarith [mul_le_mul_of_nonneg_left hf' (by positivity : 0≤w),hw]
      linarith

theorem wrapped_size_count_paper_rate {beta C m L : ℝ} (hb : 0 < beta) (hC : 0 < C)
    (hm : 0 < m) (hL : 0 < L) (hLm : L ≤ m) :
    (beta/(40*C))*sqrt (m/L) ≤
      (wrappedSizeCount (beta*m) (C*(sqrt (m*L)+L)) : ℝ) := by
  let w := C*(sqrt (m*L)+L)
  have hW0 : 0 < w := by unfold w; positivity
  have hLS : L ≤ sqrt (m*L) := by
    apply (le_sqrt (by positivity) (by positivity)).2
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hLm hL.le
  have hw : w ≤ 2*C*sqrt (m*L) := by
    unfold w
    calc
      _ ≤ C*(sqrt (m*L)+sqrt (m*L)) := mul_le_mul_of_nonneg_left (add_le_add_right hLS _) hC.le
      _ = _ := by ring
  have hIso : sqrt (m/L)*sqrt (m*L)=m := by
    rw [← sqrt_mul (by positivity : 0≤m/L),show (m/L)*(m*L)=m^2 by field_simp,
      sqrt_sq (by positivity)]
  have hFR : (beta/(40*C))*sqrt (m/L) = beta*m/(20*(2*C*sqrt (m*L))) := by
    apply (eq_div_iff (by positivity : 20*(2*C*sqrt (m*L))≠0)).2
    calc
      _ = beta*((sqrt (m/L))*sqrt (m*L)) := by field_simp; ring
      _ = _ := by rw [hIso]
  rw [hFR]
  refine (div_le_div_of_nonneg_left (by positivity : 0≤beta*m) (by positivity : 0<20*w)
    (mul_le_mul_of_nonneg_left hw (by norm_num))).trans ?_
  exact wrappedSizeCount_lower (mul_nonneg hb.le hm.le) hW0

end
end DiffusionLower.Revision20261203
