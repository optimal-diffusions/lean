import DiffusionLower.Dense.Grid

/-! # The literal sparse grid of hidden cloud sizes

Source `con:single-cloud`, `eq:xp-threshold`. The grid contains genuinely
varying positive natural cardinalities, including its one-word first cloud.
-/

open scoped BigOperators
namespace DiffusionLower.SquareRoot
noncomputable section

def logarithmicScale (m : ℕ) (esc : ℝ) : ℝ := 1 + Real.log (m / esc)
def windowWidth (m : ℕ) (esc Cwin : ℝ) : ℝ :=
  Cwin * Real.sqrt (m * logarithmicScale m esc)
def sizeCount (m : ℕ) (w : ℝ) : ℕ := 1 + ⌊(m : ℝ) / (4 * w)⌋₊
def cloudSize (w : ℝ) (ell : ℕ) : ℕ := ⌊Real.exp (4 * w * ell)⌋₊

theorem sizeCount_pos (m : ℕ) (w : ℝ) : 0 < sizeCount m w := by
  unfold sizeCount
  omega

theorem cloudSize_pos {w : ℝ} (hw : 0 ≤ w) (ell : ℕ) :
    0 < cloudSize w ell := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_exp (by positivity)

theorem cloudSize_zero (w : ℝ) : cloudSize w 0 = 1 := by
  simp [cloudSize]

theorem cloudSize_le_exp {m : ℕ} {w : ℝ} (hw : 0 < w)
    (ell : Fin (sizeCount m w)) : (cloudSize w ell : ℝ) ≤ Real.exp m := by
  have hi : (ell : ℕ) ≤ ⌊(m : ℝ) / (4 * w)⌋₊ := by
    have := ell.isLt
    unfold sizeCount at this
    omega
  have hir : (ell : ℝ) ≤ (m : ℝ) / (4 * w) :=
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  have hie : 4 * w * (ell : ℝ) ≤ m := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4*w)).mp hir
    nlinarith
  exact (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hie)

theorem quotient_lt_sizeCount (m : ℕ) (w : ℝ) :
    (m : ℝ) / (4 * w) < sizeCount m w := by
  simpa [sizeCount, Nat.cast_add, add_comm] using
    Nat.lt_floor_add_one ((m : ℝ) / (4 * w))

theorem sizeCount_le_quotient_add_one {m : ℕ} {w : ℝ} (hw : 0 < w) :
    (sizeCount m w : ℝ) ≤ (m : ℝ) / (4 * w) + 1 := by
  simp only [sizeCount, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ m / (4*w))]

/-- Flooring a positive exponential loses at most a factor two. -/
theorem exp_half_le_floor_exp {a : ℝ} (ha : 0 ≤ a) :
    Real.exp a / 2 ≤ (⌊Real.exp a⌋₊ : ℝ) := by
  have h1 : 1 ≤ (⌊Real.exp a⌋₊ : ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff _).mpr (Real.one_le_exp ha)
  have h2 := Nat.lt_floor_add_one (Real.exp a)
  linarith

theorem log_cloudSize_lower {w : ℝ} (hw : 0 ≤ w) (ell : ℕ) :
    4 * w * ell - Real.log 2 ≤ Real.log (cloudSize w ell) := by
  have hexp := exp_half_le_floor_exp (by positivity : (0 : ℝ) ≤ 4*w*ell)
  have hlog := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hexp
  rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog

theorem log_cloudSize_upper {w : ℝ} (hw : 0 ≤ w) (ell : ℕ) :
    Real.log (cloudSize w ell) ≤ 4 * w * ell := by
  have hn : (0 : ℝ) < cloudSize w ell := by exact_mod_cast cloudSize_pos hw ell
  have h := Real.log_le_log hn (Nat.floor_le (Real.exp_pos (4*w*ell)).le)
  simpa only [Real.log_exp] using h

/-- Consecutive log cardinalities are separated by more than twice the window. -/
theorem log_cloudSize_separated {w : ℝ} (hw : 1 ≤ w) {i j : ℕ} (hij : i < j) :
    2 * w < Real.log (cloudSize w j) - Real.log (cloudSize w i) := by
  have hlo := log_cloudSize_lower (by linarith : 0 ≤ w) j
  have hup := log_cloudSize_upper (by linarith : 0 ≤ w) i
  have hgap : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  nlinarith

/-- A prescribed query's window contains at most one candidate hidden size. -/
theorem window_index_unique {w I : ℝ} (hw : 1 ≤ w) {i j : ℕ}
    (hi : |Real.log (cloudSize w i) - I| ≤ w)
    (hj : |Real.log (cloudSize w j) - I| ≤ w) : i = j := by
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  rcases lt_trichotomy i j with hij | hij | hij
  · have := log_cloudSize_separated hw hij
    linarith
  · exact hij
  · have := log_cloudSize_separated hw hij
    linarith

end
end DiffusionLower.SquareRoot
