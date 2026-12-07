import DiffusionLower.Backup.ActualLocalBoundary

/-!
# Feasibility of the backup score sampler

One absolute calibration fixes the constants before all advertised parameters.
The actual measurable oracle algorithm and its probability seed law are chosen
before the score-error tolerance and every admissible input. The conclusion
uses the original Model risks and almost-sure termination, with no local
analytic premise.
-/

noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Backup

/-- The backup sampler has uniform target-first KL accuracy and the advertised
expected number of score evaluations under the original input promises. -/
theorem backup_feasibility :
    ∃ c C eps0 : ℝ, 0 < c ∧ 0 < C ∧ 0 < eps0 ∧
      ∀ (d : ℕ) (D delta eps : ℝ),
        1 ≤ D → D ≤ (d : ℝ) → 0 < delta → delta ≤ 1 → 0 < eps → eps ≤ eps0 →
        ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
          letI := mΩ
          ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
            ∃ A : Algorithm Ω (Query d) (Euc d) (Euc d),
              ∀ esc : ℝ, 0 ≤ esc → esc ≤ c*eps/Real.sqrt (backupLog d delta eps) →
                TerminatesAS A μ D delta esc ∧
                uniformCount A μ D delta esc ≤
                  ENNReal.ofReal (C*(D+backupLog d delta eps)*backupLog d delta eps^2) ∧
                uniformForwardKL A μ D delta esc ≤ ENNReal.ofReal (eps^2) := by
  obtain ⟨C0,hC0,hquad,hlinear⟩ := exists_backupCalibrationConstant
  have hC01 : 1 ≤ C0 := by linarith
  refine ⟨backupScoreConstant C0, scheduleCountConstant C0*backupStepCountFactor, 1,
    backupScoreConstant_pos hC01, backup_final_count_constant_pos hC01, zero_lt_one, ?_⟩
  intro d D delta eps hD hDd hdelta hdelta1 he he1
  let K := scheduleCount delta (calibratedTerminal C0 d eps) (calibratedG C0 D d delta eps)
  let S := calibratedScoreProgram d C0 D delta eps hC01 hD hDd hdelta hdelta1 he he1
  refine ⟨ScoreSamplerSeed d K, inferInstance, scoreSamplerLaw d S, inferInstance,
    scoreSamplerAlgorithm S, ?_⟩
  intro esc hesc0 hesc
  refine ⟨calibratedScoreProgram_terminatesAS d C0 D delta eps hC01 hD hDd
    hdelta hdelta1 he he1 esc, calibratedScoreProgram_uniformCount d C0 D delta eps
    hC01 hD hDd hdelta hdelta1 he he1 esc, ?_⟩
  apply iSup_le
  intro I
  exact calibratedScoreAlgorithm_kl_le d C0 D delta eps esc hC0 hD hDd
    hdelta hdelta1 he he1 hquad hlinear hesc0 hesc I

end DiffusionLower.Backup
