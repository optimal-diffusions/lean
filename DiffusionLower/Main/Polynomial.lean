import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Basic.ENNReal.Real

/-! # Explicit precision logarithms in a fixed polynomial-tolerance range

Source `thm:main`, the scalar comparison following `eq:explicit-combined`.
The exact contract was independently reviewed by `m5_construction` and
released by the coordinator on 2026-10-17.
-/

open scoped ENNReal

namespace DiffusionLower.Main
noncomputable section

theorem score_pos_of_polynomial {D a esc : ℝ} (hD : 0 < D)
    (hlow : D ^ (-a) ≤ esc) : 0 < esc :=
  (Real.rpow_pos_of_pos hD (-a)).trans_le hlow

theorem precisionLog_pos {D esc : ℝ} (hD : 1 ≤ D) (hesc : 0 < esc)
    (hesc1 : esc ≤ 1) : 0 < 1 + Real.log (D / esc) := by
  have hratio : 1 ≤ D / esc := (le_div_iff₀ hesc).mpr (by linarith)
  linarith [Real.log_nonneg hratio]

theorem polynomial_log_bound {D a esc : ℝ} (hD : 0 < D) (ha : 0 ≤ a)
    (hlow : D ^ (-a) ≤ esc) :
    1 + Real.log (D / esc) ≤ (1 + a) * (1 + Real.log D) := by
  have hesc := score_pos_of_polynomial hD hlow
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hD (-a)) hlow
  rw [Real.log_rpow hD] at hlog
  rw [Real.log_div hD.ne' hesc.ne']
  nlinarith

theorem sqrt_one_add_ge_one {a : ℝ} (ha : 0 ≤ a) : 1 ≤ Real.sqrt (1 + a) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + a by linarith)
  have hn := Real.sqrt_nonneg (1 + a)
  nlinarith

/-- The precision-dependent square-root term contains its polynomial-range form. -/
theorem polynomial_sqrt_comparison {D a esc : ℝ} (hD : 2 ≤ D) (ha : 0 < a)
    (hlow : D ^ (-a) ≤ esc) (hesc1 : esc ≤ 1) :
    (1 / Real.sqrt (1 + a)) * Real.sqrt (D / (1 + Real.log D)) ≤
      Real.sqrt (D / (1 + Real.log (D / esc))) := by
  have hD0 : 0 < D := by linarith
  have hesc := score_pos_of_polynomial hD0 hlow
  have hL : 0 < 1 + Real.log (D / esc) := precisionLog_pos (by linarith) hesc hesc1
  have hH : 0 < 1 + Real.log D := by linarith [Real.log_nonneg (show 1 ≤ D by linarith)]
  have ha1 : 0 < 1 + a := by linarith
  have hden : 1 + Real.log (D / esc) ≤ (1 + a) * (1 + Real.log D) :=
    polynomial_log_bound hD0 ha.le hlow
  have hratio : D / ((1 + a) * (1 + Real.log D)) ≤
      D / (1 + Real.log (D / esc)) :=
    div_le_div_of_nonneg_left hD0.le hL hden
  have hs := Real.sqrt_le_sqrt hratio
  have heq : Real.sqrt (D / ((1 + a) * (1 + Real.log D))) =
      (1 / Real.sqrt (1 + a)) * Real.sqrt (D / (1 + Real.log D)) := by
    rw [Real.sqrt_div hD0.le, Real.sqrt_mul ha1.le,
      Real.sqrt_div hD0.le]
    ring
  rwa [heq] at hs

/-- Joining two actual extended-valued query bounds never assumes finite count. -/
theorem combine_count_bounds {cD cS S R : ℝ} {q : ℝ≥0∞}
    (hD : ENNReal.ofReal (cD * max 1 R) ≤ q)
    (hS : ENNReal.ofReal (cS * max 1 S) ≤ q) :
    ENNReal.ofReal (min cD cS * max 1 (max S R)) ≤ q := by
  rcases le_total S R with h | h
  · rw [max_eq_right h]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)))).trans hD
  · rw [max_eq_left h]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)))).trans hS

end
end DiffusionLower.Main
