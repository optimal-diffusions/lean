import DiffusionLower.Backup.LocalMajorant
import DiffusionLower.Backup.ScheduledClipping
import DiffusionLower.Backup.ScheduledMajorantTransport
import DiffusionLower.Backup.FinalAssembly

/-! # Actual local majorants and unconditional accuracy of the calibrated sampler
The exact boundary contract passed distinct source/count review and root
release on 2026-10-17. Every local hypothesis is discharged from the literal
schedule and original Input promises; no analytic certificate remains. -/
noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Backup

/-- Construct the actual local boundary required by the scheduled KL assembly. -/
theorem calibratedScoreAlgorithm_actual_local_majorants
    (d : ℕ) (C D delta eps esc : ℝ) (hC : 2 ≤ C) (hD : 1 ≤ D) (hDd : D ≤ (d : ℝ))
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1)
    (hquad : 384*(backupCalibrationEnvelope C)^2 ≤ C)
    (hlinear : 6144*backupCalibrationEnvelope C ≤ C) (I : Input d D delta esc) :
    let G := calibratedG C D d delta eps
    let K := scheduleCount delta (calibratedTerminal C d eps) G
    let S := calibratedScoreProgram d C D delta eps (by linarith) hD hDd hdelta hdelta1 he he1
    ∀ k : Fin K, ∃ c : Euc d → ℝ≥0∞, Measurable c ∧
      (∀ᵐ y ∂scheduledTrueLaw I.prior delta G (k.val+1),
        klDiv (scheduledReverseRow I.prior delta G k.val y) (scoreStepKernel (S.params k) I.oracle y) ≤ c y) ∧
      (∫⁻ y, c y ∂scheduledTrueLaw I.prior delta G (k.val+1)) ≤
        ENNReal.ofReal (backupLocalConstant*(backupTolerance eps K+
          ((scheduleTime delta G (k.val+1)-scheduleTime delta G k.val)/scheduleTime delta G k.val)*esc^2)) := by
  dsimp only
  let G := calibratedG C D d delta eps
  let K := scheduleCount delta (calibratedTerminal C d eps) G
  let tau := backupTolerance eps K
  let ell := backupClipPower tau
  have hC1 : 1 ≤ C := by linarith
  have hdimen : 1 ≤ (d : ℝ) := hD.trans hDd
  have hG : 1 ≤ G := calibratedG_ge_one hC1 hD hdimen hdelta hdelta1 he he1
  have hGp : 0 < G := by linarith
  have hπ := admissible_memLp_two I.prior_ok
  obtain ⟨htau,_htau1,hell,hq,_hl⟩ := calibrated_backup_clipping_gates
    hC hD hDd hdimen hdelta hdelta1 he he1 hquad hlinear
  change 0 < tau at htau
  change 2 ≤ ell at hell
  change 384*ell^2 ≤ G at hq
  intro k
  let t := scheduleTime delta G k.val
  let Delta := scheduledIncrement delta G k.val
  let cPhys := localMajorant I.prior I.oracle t Delta ell
  let cVP := scheduledPhysicalMajorant delta G k.val cPhys
  have ht : 0 < t := scheduleTime_pos hdelta hG k.val
  have hDelta : 0 < Delta := scheduledIncrement_pos hdelta hG k.val
  have hs : delta ≤ t := scheduled_time_ge_initial delta G hdelta hG k.val
  have hgate : idealClippingTheta t Delta ell ≤ 1 := by
    rw [scheduled_idealClippingTheta delta G ell hdelta hG k.val]
    exact (div_le_one hGp).mpr hq
  obtain ⟨_hJm,_hJi,hJ,_hJkl⟩ := calibrated_idealClippingMajorant
    C D delta eps esc hC hD hDd hdelta hdelta1 he he1 hquad hlinear I k.val
  have hcm : Measurable cPhys := measurable_localMajorant I.prior hπ I.measurable_oracle ht hDelta ell
  have hrow : ∀ᵐ y ∂smoothed I.prior (t+Delta),
      klDiv (reverseKernel I.prior t Delta y) (physicalApproxKernel I.oracle t Delta 1 y) ≤ cPhys y :=
    physicalApproxKernel_kl_le_localMajorant_ae I.prior hπ I.field_ok ht hDelta hs hell hgate
  have hint : (∫⁻ y, cPhys y ∂smoothed I.prior (t+Delta)) ≤
      ENNReal.ofReal (backupLocalConstant*(tau+Delta/t*esc^2)) :=
    lintegral_localMajorant_le I.prior hπ I.field_ok ht hDelta hs htau.le hgate hJ
  have htransport := scheduledPhysicalMajorant_transport I.prior delta G 1 hdelta hG (by norm_num)
    I.measurable_oracle k.val cPhys hcm hrow hint
  refine ⟨cVP,htransport.1,?_,?_⟩
  · exact htransport.2.1
  · exact htransport.2.2

/-- Actual target-first accuracy, with no local analytic hypotheses. -/
theorem calibratedScoreAlgorithm_kl_le
    (d : ℕ) (C D delta eps esc : ℝ) (hC : 2 ≤ C) (hD : 1 ≤ D) (hDd : D ≤ (d : ℝ))
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1)
    (hquad : 384*(backupCalibrationEnvelope C)^2 ≤ C)
    (hlinear : 6144*backupCalibrationEnvelope C ≤ C)
    (hesc0 : 0 ≤ esc) (hesc : esc ≤ backupScoreConstant C*eps/Real.sqrt (backupLog d delta eps))
    (I : Input d D delta esc) :
    let S := calibratedScoreProgram d C D delta eps (by linarith) hD hDd hdelta hdelta1 he he1
    klDiv I.target (outputLaw (scoreSamplerAlgorithm S) (scoreSamplerLaw d S) I) ≤ ENNReal.ofReal (eps^2) := by
  apply calibratedScoreAlgorithm_kl_le_of_local_majorants d C D delta eps esc
    hC hD hDd hdelta hdelta1 he he1 hesc0 hesc I
  exact calibratedScoreAlgorithm_actual_local_majorants d C D delta eps esc
    hC hD hDd hdelta hdelta1 he he1 hquad hlinear I

end DiffusionLower.Backup
