import DiffusionLower.Dense.RevisedFixedParameters
import DiffusionLower.SquareRoot.RevisedTheorem31

/-! Floor calibration and scalar assembly for intrinsic dimension. -/

open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section

def windowTerm (D esc : ℝ) : ℝ :=
  if 0 < esc then Real.sqrt (D/Real.log (D/esc)) else 0

def intrinsicTail (D : ℝ) : ℝ := 2*Real.exp (-Dense.Revised.tailRate*D/2)

def massTerm (D esc eps : ℝ) : ℝ := D*esc^2/(eps^2+intrinsicTail D)

theorem intrinsicTail_pos (D : ℝ) : 0 < intrinsicTail D := by unfold intrinsicTail; positivity

theorem floor_geometry {D : ℝ} (hD : 2 ≤ D) :
    D ≤ 2*(⌊D⌋₊:ℝ) ∧ (⌊D⌋₊:ℝ) ≤ D := by
  have hi := Nat.lt_floor_add_one D
  exact ⟨by linarith,Nat.floor_le (by linarith)⟩

theorem windowTerm_floor {D esc : ℝ} (hD : 2 ≤ D) (hm : 4 ≤ ⌊D⌋₊)
    (he : 0 < esc) (he' : esc ≤ 1) :
    windowTerm D esc ≤ 2*Real.sqrt ((⌊D⌋₊:ℝ)/SquareRoot.Revised.scale ⌊D⌋₊ esc) := by
  let m := ⌊D⌋₊
  obtain ⟨hF,hFD⟩ := floor_geometry hD
  have hL : 0 < SquareRoot.Revised.scale m esc :=
    SquareRoot.Revised.scale_pos (show 2 ≤ m by omega) he he'
  have hL' : SquareRoot.Revised.scale m esc ≤ Real.log (D/esc) := by
    unfold SquareRoot.Revised.scale
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact Real.log_le_log (div_pos hm' he) (div_le_div_of_nonneg_right hFD he.le)
  have hu := div_le_div_of_nonneg_left (by linarith : 0 ≤ D) hL hL'
  have hv := div_le_div_of_nonneg_right hF hL.le
  rw [windowTerm,ite_eq_left he]
  apply (Real.sqrt_le_sqrt (hu.trans hv)).trans
  rw [mul_div_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).2 (by norm_num))
    (Real.sqrt_nonneg _)

theorem massTerm_floor {D esc eps : ℝ} (hD : 2 ≤ D) :
    massTerm D esc eps ≤ 2*((⌊D⌋₊:ℝ)*esc^2/(eps^2+Dense.Revised.tail ⌊D⌋₊)) := by
  obtain ⟨hF,_⟩ := floor_geometry hD
  have htail : Dense.Revised.tail ⌊D⌋₊ ≤ intrinsicTail D := by
    unfold Dense.Revised.tail intrinsicTail
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hF Dense.Revised.tailRate_pos.le
    nlinarith
  have hB : 0 < eps^2+Dense.Revised.tail ⌊D⌋₊ := add_pos_of_nonneg_of_pos (sq_nonneg _) (Dense.Revised.tail_pos _)
  unfold massTerm
  calc
    _ ≤ D*esc^2/(eps^2+Dense.Revised.tail ⌊D⌋₊) :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith : 0 ≤ D) (sq_nonneg _)) hB
        (add_le_add le_rfl htail)
    _ ≤ 2*(↑⌊D⌋₊*esc^2/(eps^2+Dense.Revised.tail ⌊D⌋₊)) := by
      rw [← mul_div_assoc,← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hF (sq_nonneg _)) hB.le

theorem max_grow_le {a b : ℝ} (h : a ≤ 2*b) : max 1 a ≤ 2*max 1 b := by
  apply max_le
  · have hr := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) b) (by norm_num : (0:ℝ)≤2)
    linarith
  · exact h.trans (mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) b) (by norm_num))

theorem common_query_rate {q : ℝ≥0∞} {W R c₁ c₂ : ℝ}
    (hw : ENNReal.ofReal (c₁*max 1 W) ≤ q) (hr : ENNReal.ofReal (c₂*max 1 R) ≤ q) :
    ENNReal.ofReal (min c₁ c₂*max 1 (max W R)) ≤ q := by
  have hW : 0 ≤ max 1 W := zero_le_one.trans (le_max_left _ _)
  have hR : 0 ≤ max 1 R := zero_le_one.trans (le_max_left _ _)
  rcases le_total W R with he | he
  · rw [max_eq_right he]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hR)).trans hr
  · rw [max_eq_left he]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hW)).trans hw

end
end DiffusionLower.RevisedPadding
