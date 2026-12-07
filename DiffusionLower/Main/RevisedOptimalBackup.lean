import DiffusionLower.Main.RevisedUpperMergeScalars
import DiffusionLower.Model.RevisedCanonicalExtension
import DiffusionLower.Backup.Main

/-! Actual source-certified backup at the current paper feasibility scale. -/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.RevisedPadding
noncomputable section

theorem positive_backup_upper_paper :
    ∃ cUpper CUpper eps₀ : ℝ, 0 < cUpper ∧ 0 < CUpper ∧ 0 < eps₀ ∧
      ∀ (d : ℕ) (D δ esc eps : ℝ), 1 ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → 0 < eps → eps ≤ eps₀ →
        esc ≤ cUpper*eps/Real.sqrt (paperAccuracyLog d δ eps) →
        positiveForwardOptimalCount.{0} (Set.univ : Set (Input d D δ esc)) eps ≤
          ENNReal.ofReal (CUpper*(D+Backup.backupLog (d:ℝ) δ eps)*(Backup.backupLog (d:ℝ) δ eps)^2) := by
  obtain ⟨gB,cB,η,hgB,hcB,hη,hBackup⟩ := Backup.backup_feasibility
  let c := gB/Real.sqrt 3
  let eps₀ := min η (1/16)
  refine ⟨c,cB,eps₀,div_pos hgB (by positivity),hcB,lt_min hη (by norm_num),?_⟩
  intro d D δ esc eps hD hDd hδ hδ' he hp hp' hGate
  let L := paperAccuracyLog d δ eps
  let Lold := Backup.backupLog (d:ℝ) δ eps
  have hd' : (1:ℝ) ≤ d := hD.trans hDd
  have hd : 1 ≤ d := by exact_mod_cast hd'
  have he16 : eps ≤ 1/16 := hp'.trans (min_le_right _ _)
  have hL : 1 ≤ L := paperAccuracyLog_ge_one hd hδ hδ' hp he16
  have hLold : 0 < Lold := by
    have hArg : 0 < (d:ℝ)/(Real.sqrt δ*eps) :=
      div_pos (zero_lt_one.trans_le hd') (mul_pos (Real.sqrt_pos.2 hδ) hp)
    unfold Lold Backup.backupLog
    rw [mul_div_assoc,Real.log_mul (by norm_num) hArg.ne']
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (add_nonneg (Real.log_nonneg (by norm_num)) (zero_le_one.trans hL))
  have hlog : Lold ≤ 3*L := shifted_accuracy_log_le hd hδ hδ' hp he16
  have hGateB : esc ≤ gB*eps/Real.sqrt Lold :=
    gate_transfer_by_sqrt (zero_lt_one.trans_le hL) hLold hgB.le hp.le hlog hGate
  obtain ⟨Ω,hΩ,ν,hν,A,hA⟩ := hBackup d D δ eps hD hDd hδ hδ' hp (hp'.trans (min_le_left _ _))
  let _ := hΩ
  let _ := hν
  obtain ⟨hTerm,hCount,hRisk⟩ := hA esc he hGateB
  have hNow : positiveTerminatesOn A.restrictPositive ν
      (Set.univ : Set (Input d D δ esc)) := canonicalExtension_terminates A ν hδ _ hTerm
  have hKL : positiveForwardKLOn A.restrictPositive ν
      (Set.univ : Set (Input d D δ esc)) ≤ ENNReal.ofReal (eps^2) :=
    (canonicalExtension_forward_le A ν hδ _).trans hRisk
  have hCst := (positiveForwardOptimalCount_le Set.univ eps Ω A.restrictPositive ν hNow hKL).trans
    ((canonicalExtension_count_le A ν hδ _).trans hCount)
  exact hCst

end
end DiffusionLower.RevisedPadding
