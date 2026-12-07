import DiffusionLower.Main.RevisedOptimalBackup
import DiffusionLower.Main.TradeoffUpper

/-! The two actual, previously checked target-first KL programs are combined at
the current paper feasibility gate. The canonical positive-address adapter
does not increase the charged query count. -/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.RevisedPadding
noncomputable section

theorem positive_forward_optimal_upper_paper :
    ∃ cUpper CUpper exponent eps₀ : ℝ,
      0 < cUpper ∧ 0 < CUpper ∧ 0 < exponent ∧ 0 < eps₀ ∧
      ∀ (d : ℕ) (D δ esc eps : ℝ), 2 ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → 0 < eps → eps ≤ eps₀ →
        esc ≤ cUpper*eps/Real.sqrt (paperAccuracyLog d δ eps) →
        positiveForwardOptimalCount.{0} (Set.univ : Set (Input d D δ esc)) eps ≤
          ENNReal.ofReal (CUpper*(paperAccuracyLog d δ eps)^exponent*
            max (Real.sqrt D) (D*esc^2/eps^2)) := by
  obtain ⟨gB,cB,η,hgB,hcB,hη,hBackup⟩ := positive_backup_upper_paper
  let g := TradeoffUpper.scoreConstant
  let p := TradeoffUpper.scoreExponent
  let a := TradeoffUpper.matchingConstant
  let t := TradeoffUpper.matchingExponent
  let ℓ := legacyMergeExponent p t
  let C := legacyMergeConstant g a cB
  have hℓ : 0 < ℓ := TradeoffUpper.matchingExponent_pos.trans_le (le_max_left _ _)
  have hC : 0 < C := TradeoffUpper.matchingConstant_pos.trans_le (le_max_left _ _)
  let eps₀ := min η (1/16)
  refine ⟨gB,C*3^ℓ,ℓ,eps₀,hgB,
    mul_pos hC (by positivity),hℓ,lt_min hη (by norm_num),?_⟩
  intro d D δ esc eps hD hDd hδ hδ' he hp hp' hGate
  let L := paperAccuracyLog d δ eps
  let Lold := TradeoffLower.accuracyLog d δ eps
  let optimum := positiveForwardOptimalCount.{0} (Set.univ : Set (Input d D δ esc)) eps
  have hD1 : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2).trans hD
  have hd' : (1:ℝ) ≤ d := hD1.trans hDd
  have hd : 1 ≤ d := by exact_mod_cast hd'
  have he16 : eps ≤ 1/16 := hp'.trans (min_le_right _ _)
  have hL : 1 ≤ L := paperAccuracyLog_ge_one hd hδ hδ' hp he16
  have hLold : 1 ≤ Lold :=
    (TradeoffLower.accuracyLog_bounds hD hDd hδ hδ' hp (he16.trans (by norm_num))).1
  have hlog : Lold ≤ 3*L := shifted_accuracy_log_le hd hδ hδ' hp he16
  have hadaptive (h : esc ≤ g*eps/Lold^p) :
      optimum ≤ ENNReal.ofReal (a*Lold^t*max (Real.sqrt D) (D*esc^2/eps^2)) :=
    (positive_optimum_le_total_optimum.{0} Set.univ hδ eps).trans
      (TradeoffUpper.forward_optimal_matching_upper.{0} hD hDd hδ hδ' hp he16 he h)
  have hbackup : optimum ≤ ENNReal.ofReal (cB*(D+Lold)*Lold^2) :=
    hBackup d D δ esc eps hD1 hDd hδ hδ' he hp (hp'.trans (min_le_left _ _)) hGate
  have hMerged := legacy_two_regime_bound hD1 hLold hp he
    TradeoffUpper.scoreConstant_pos TradeoffUpper.scoreExponent_pos.le
    TradeoffUpper.matchingConstant_pos.le hcB.le hadaptive hbackup
  apply hMerged.trans
  apply ENNReal.ofReal_le_ofReal
  have hPow := Real.rpow_le_rpow (zero_le_one.trans hLold) hlog hℓ.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (zero_le_one.trans hL)] at hPow
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC.le)
    (by have h := Real.sqrt_nonneg D; exact h.trans (le_max_left _ _))).trans_eq
  ring

end
end DiffusionLower.RevisedPadding
