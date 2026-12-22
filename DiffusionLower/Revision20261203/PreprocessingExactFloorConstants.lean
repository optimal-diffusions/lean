import DiffusionLower.Revision20261203.PreprocessingExactCenters
import DiffusionLower.Revision20261203.PreprocessingExactCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A completely explicit numerical extraction of an absolute online-
query floor from the physical signed-family lower bound. -/

open MeasureTheory Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

theorem exact_score_floor_positive_fresh_cost {M d : ℕ} {B : ℝ} (hB : 0 < B)
    (hM : 32 ≤ M) {P q τ : ℝ≥0∞}
    (hDecode : (2*M:ℝ)*exp (-(d:ℝ)/8) ≤ 1/(256*B))
    (hDebits : τ+P/(exactScoreOfflineCap M d:ℝ≥0∞) ≤ ENNReal.ofReal (1/(1024*B)))
    (hFloor : ENNReal.ofReal (1/(128*B) - (2*M:ℝ)*exp (-(d:ℝ)/8)) *
      (1-ENNReal.ofReal (exp (-(M:ℝ)/32))) ≤ τ+P/(exactScoreOfflineCap M d:ℝ≥0∞)+q) :
    ENNReal.ofReal (1/(1024*B)) ≤ q := by
  have hM' : (32:ℝ) ≤ M := by exact_mod_cast hM
  have hCast : ENNReal.ofReal ((1:ℝ)/2) = (1/2:ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hSmall : ENNReal.ofReal (exp (-(M:ℝ)/32)) ≤ (1/2:ℝ≥0∞) := by
    have H : exp (-(M:ℝ)/32) ≤ (1/2:ℝ) := by
      apply (exp_le_exp.2 (by linarith : -(M:ℝ)/32 ≤ -1)).trans
      rw [exp_neg,one_div]
      exact inv_anti₀ (by norm_num) exp_one_gt_two.le
    rw [← hCast]
    exact ENNReal.ofReal_le_ofReal H
  have hHalf : (1/2:ℝ≥0∞) ≤ 1-ENNReal.ofReal (exp (-(M:ℝ)/32)) :=
    (tsub_le_tsub_left hSmall 1).trans' (by norm_num)
  have hC : (1/(256*B):ℝ) ≤ 1/(128*B) - (2*M:ℝ)*exp (-(d:ℝ)/8) := by
    refine le_sub_iff_add_le.mpr ?_
    apply (add_le_add le_rfl hDecode).trans_eq
    field_simp
    norm_num
  have hMul : ENNReal.ofReal (1/(256*B))*(1/2:ℝ≥0∞) =
      ENNReal.ofReal (1/(1024*B))+ENNReal.ofReal (1/(1024*B)) := by
    rw [← hCast,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  have h := (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) hHalf).trans (hFloor.trans
    (add_le_add hDebits le_rfl))
  rw [hMul] at h
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h

end
end DiffusionLower.Revision20261203
