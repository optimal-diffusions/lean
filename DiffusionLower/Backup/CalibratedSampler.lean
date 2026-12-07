import DiffusionLower.Backup.FinalCalibration
import DiffusionLower.Backup.ScheduleProgram
import DiffusionLower.Model.Class

/-!
# One calibrated oracle sampler before the input is chosen

The actual program, canonical product seed law and Algorithm use only the
advertised numeric parameters. Uniform AS termination and expected count
hold for every admissible measurable field, regardless of its score error.
No accuracy conclusion is asserted here.
-/

noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Backup

def calibratedScoreProgram (d : ℕ) (C D delta eps : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hDd : D ≤ (d : ℝ)) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (he : 0 < eps) (he1 : eps ≤ 1) :
    ScoreMachineProgram (scheduleCount delta (calibratedTerminal C d eps) (calibratedG C D d delta eps)) :=
  scheduledScoreProgram delta (calibratedTerminal C d eps) (calibratedG C D d delta eps)
    backupClipping hdelta (calibratedG_ge_one hC hD (hD.trans hDd) hdelta hdelta1 he he1) (by norm_num [backupClipping])

theorem calibratedScoreProgram_terminatesAS (d : ℕ) (C D delta eps : ℝ)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hDd : D ≤ (d : ℝ)) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (he : 0 < eps) (he1 : eps ≤ 1) (esc : ℝ) :
    let S := calibratedScoreProgram d C D delta eps hC hD hDd hdelta hdelta1 he he1
    TerminatesAS (scoreSamplerAlgorithm S) (scoreSamplerLaw d S) D delta esc := by
  dsimp only
  intro I
  exact scoreSamplerAlgorithm_nonhalting_null _ I.oracle I.measurable_oracle

theorem calibratedScoreProgram_uniformCount (d : ℕ) (C D delta eps : ℝ)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hDd : D ≤ (d : ℝ)) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (he : 0 < eps) (he1 : eps ≤ 1) (esc : ℝ) :
    let S := calibratedScoreProgram d C D delta eps hC hD hDd hdelta hdelta1 he he1
    uniformCount (scoreSamplerAlgorithm S) (scoreSamplerLaw d S) D delta esc ≤
      ENNReal.ofReal ((scheduleCountConstant C*backupStepCountFactor)*
        (D+backupLog d delta eps)*backupLog d delta eps^2) := by
  dsimp only
  apply iSup_le
  intro I
  apply (scoreSamplerAlgorithm_expected_count_le _ I.oracle I.measurable_oracle).trans
  apply ENNReal.ofReal_le_ofReal
  simpa only [calibratedScoreProgram,scheduledScoreProgram,backupClipping,mul_one,backupStepCountFactor] using
    (calibrated_count_with_step_factor_le hC hD (hD.trans hDd) hdelta hdelta1 he he1)

theorem calibratedScoreProgram_query_variance_ge (d : ℕ) (C D delta eps : ℝ)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hDd : D ≤ (d : ℝ)) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (he : 0 < eps) (he1 : eps ≤ 1)
    (seed : ScoreSamplerSeed d (scheduleCount delta (calibratedTerminal C d eps) (calibratedG C D d delta eps)))
    (f : Query d → Euc d) (n : ℕ)
    (hactive : (scoreSamplerAlgorithm
      (calibratedScoreProgram d C D delta eps hC hD hDd hdelta hdelta1 he he1)).Active f seed n) :
    delta ≤ ((scoreSamplerAlgorithm
      (calibratedScoreProgram d C D delta eps hC hD hDd hdelta hdelta1 he he1)).nthQuery f seed n).1 :=
  scheduledScoreProgram_query_variance_ge _ _ _ _ hdelta
    (calibratedG_ge_one hC hD (hD.trans hDd) hdelta hdelta1 he he1) (by norm_num [backupClipping])
    seed f n hactive

end DiffusionLower.Backup
