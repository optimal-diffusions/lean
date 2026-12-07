import DiffusionLower.Backup.FinalCalibration
import DiffusionLower.Backup.ScheduledChains
import DiffusionLower.Backup.IdealClippingMajorant

/-!
# Actual clipping bounds on the calibrated schedule

The exact theta identity and original intrinsic cap discharge the ideal
clipping hypotheses. No approximate-local theorem is used.
-/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Backup

theorem scheduled_idealClippingTheta (delta G ell : ℝ) (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    idealClippingTheta (scheduleTime delta G k) (scheduledIncrement delta G k) ell = 384*ell^2/G := by
  have ht := scheduleTime_pos hd hG k
  have hi := scheduledIncrement_pos hd hG k
  calc
    _ = 384*ell^2*(scheduledIncrement delta G k/scheduleTime delta G k) := by
      unfold idealClippingTheta reverseVariance
      field_simp [ht.ne',(add_pos ht hi).ne']
    _ = _ := by rw [scheduledIncrement,schedule_fractional_increment hd hG]; ring

theorem scheduled_time_ge_initial (delta G : ℝ) (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    delta ≤ scheduleTime delta G k := by
  simpa only [scheduleTime_zero] using scheduleTime_monotone hd hG (Nat.zero_le k)

theorem scheduled_intrinsic_le {d : ℕ} {D delta esc G : ℝ} (I : Input d D delta esc)
    (hd : 0 < delta) (hG : 1 ≤ G) (k : ℕ) :
    SqrtDiffusion.Channel.intrinsicDimension d (scheduleTime delta G k) I.prior.support ≤ D :=
  (SqrtDiffusion.Channel.intrinsicDimension_antitone_time d hd
    (scheduled_time_ge_initial delta G hd hG k) I.prior.support).trans I.prior_ok.intrinsic

theorem calibrated_idealClippingMajorant {d : ℕ} (C D delta eps esc : ℝ)
    (hC : 2 ≤ C) (hD : 1 ≤ D) (hDd : D ≤ (d : ℝ)) (hd : 0 < delta) (hd1 : delta ≤ 1)
    (he : 0 < eps) (he1 : eps ≤ 1)
    (hquad : 384*(backupCalibrationEnvelope C)^2 ≤ C)
    (hlinear : 6144*backupCalibrationEnvelope C ≤ C) (I : Input d D delta esc) (k : ℕ) :
    let G := calibratedG C D d delta eps
    let K := scheduleCount delta (calibratedTerminal C d eps) G
    let tau := backupTolerance eps K
    let ell := backupClipPower tau
    let t := scheduleTime delta G k
    let Delta := scheduledIncrement delta G k
    Measurable (idealClippingMajorant I.prior t Delta 1 ell) ∧
      Integrable (idealClippingMajorant I.prior t Delta 1 ell) (smoothed I.prior (t+Delta)) ∧
      (∫ y, idealClippingMajorant I.prior t Delta 1 ell y ∂smoothed I.prior (t+Delta)) ≤ tau ∧
      (∀ᵐ y ∂smoothed I.prior (t+Delta), klDiv (reverseKernel I.prior t Delta y)
        (idealClippedKernel I.prior t Delta 1 y) ≤ ENNReal.ofReal (idealClippingMajorant I.prior t Delta 1 ell y)) := by
  dsimp only
  let G := calibratedG C D d delta eps
  let K := scheduleCount delta (calibratedTerminal C d eps) G
  let tau := backupTolerance eps K
  let ell := backupClipPower tau
  let t := scheduleTime delta G k
  let Delta := scheduledIncrement delta G k
  have hC1 : 1 ≤ C := by linarith
  have hdimen : 1 ≤ (d : ℝ) := hD.trans hDd
  have hG : 1 ≤ G := calibratedG_ge_one hC1 hD hdimen hd hd1 he he1
  have hGp : 0 < G := by linarith
  have ht : 0 < t := scheduleTime_pos hd hG k
  have hDelta : 0 < Delta := scheduledIncrement_pos hd hG k
  obtain ⟨htau,htau1,hell,hq,hl⟩ := calibrated_backup_clipping_gates
    hC hD hDd hdimen hd hd1 he he1 hquad hlinear
  change 0 < tau at htau
  change tau ≤ 1 at htau1
  change 2 ≤ ell at hell
  change 384*ell^2 ≤ G at hq
  change 6144*ell*D ≤ G at hl
  have htheta : idealClippingTheta t Delta ell = 384*ell^2/G := scheduled_idealClippingTheta delta G ell hd hG k
  have htheta0 : 0 ≤ idealClippingTheta t Delta ell := by rw [htheta]; positivity
  have hgates := backup_clipping_gates (show 0 ≤ ell by linarith) hGp hq hl
  have hgate : idealClippingTheta t Delta ell ≤ 1 := by rw [htheta]; exact hgates.1
  have hgateD : 16*idealClippingTheta t Delta ell*D ≤ ell := by rw [htheta]; exact hgates.2
  have hdim : SqrtDiffusion.Channel.intrinsicDimension d (t+Delta) I.prior.support ≤ D := by
    change SqrtDiffusion.Channel.intrinsicDimension d
      (scheduleTime delta G k+scheduledIncrement delta G k) I.prior.support ≤ D
    rw [scheduleTime_add_increment]
    exact scheduled_intrinsic_le I hd hG (k+1)
  have hF : idealClippingFbar I.prior t Delta 1 ell ≤
      4*Real.exp (8-4*ell+16*idealClippingTheta t Delta ell*D) := by
    unfold idealClippingFbar
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hdim (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) htheta0)
    nlinarith
  obtain ⟨hi,hb⟩ := idealClippingMajorant_integrable_and_bound I.prior ht hDelta hgate
  have herr := backup_clipping_error_le htau htau1 hgateD
  have hbudget : Real.sqrt (idealClippingFbar I.prior t Delta 1 ell)+
      idealClippingFbar I.prior t Delta 1 ell ≤ tau :=
    (add_le_add (Real.sqrt_le_sqrt hF) hF).trans herr
  refine ⟨measurable_idealClippingMajorant I.prior ht hDelta 1 ell,hi,hb.trans hbudget,?_⟩
  exact (idealClipping_actual_majorant I.prior (admissible_memLp_two I.prior_ok)
    ht hDelta (by norm_num) hell hgate).1

end DiffusionLower.Backup
