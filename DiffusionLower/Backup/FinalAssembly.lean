import DiffusionLower.Backup.CalibratedSampler
import DiffusionLower.Backup.ScheduledKL

/-!
# Conditional final accuracy assembly for the calibrated actual sampler

The local majorant premise is explicit. Discharging it from the actual
approximate-score analysis remains necessary before final feasibility.
-/

noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace DiffusionLower.Backup

theorem calibratedScoreAlgorithm_kl_le_of_local_majorants
    (d : ℕ) (C D delta eps esc : ℝ) (hC : 2 ≤ C) (hD : 1 ≤ D) (hDd : D ≤ (d : ℝ))
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1)
    (hesc0 : 0 ≤ esc) (hesc : esc ≤ backupScoreConstant C*eps/Real.sqrt (backupLog d delta eps))
    (I : Input d D delta esc) :
    let G := calibratedG C D d delta eps
    let K := scheduleCount delta (calibratedTerminal C d eps) G
    let S := calibratedScoreProgram d C D delta eps (by linarith) hD hDd hdelta hdelta1 he he1
    (∀ k : Fin K, ∃ c : Euc d → ℝ≥0∞, Measurable c ∧
      (∀ᵐ y ∂scheduledTrueLaw I.prior delta G (k.val+1),
        klDiv (scheduledReverseRow I.prior delta G k.val y) (scoreStepKernel (S.params k) I.oracle y) ≤ c y) ∧
      (∫⁻ y, c y ∂scheduledTrueLaw I.prior delta G (k.val+1)) ≤
        ENNReal.ofReal (backupLocalConstant*(backupTolerance eps K+
          ((scheduleTime delta G (k.val+1)-scheduleTime delta G k.val)/scheduleTime delta G k.val)*esc^2))) →
    klDiv I.target (outputLaw (scoreSamplerAlgorithm S) (scoreSamplerLaw d S) I) ≤ ENNReal.ofReal (eps^2) := by
  dsimp only
  intro hlocal
  let G := calibratedG C D d delta eps
  let K := scheduleCount delta (calibratedTerminal C d eps) G
  let S := calibratedScoreProgram d C D delta eps (by linarith) hD hDd hdelta hdelta1 he he1
  let tau := backupTolerance eps K
  change klDiv I.target (outputLaw (scoreSamplerAlgorithm S) (scoreSamplerLaw d S) I) ≤ _
  have hC1 : 1 ≤ C := by linarith
  have hd : 1 ≤ (d : ℝ) := hD.trans hDd
  have hg : 1 ≤ G := calibratedG_ge_one hC1 hD hd hdelta hdelta1 he he1
  have ht := backupTolerance_bounds he he1 K
  have hA := backupLocalConstant_pos
  choose c hc hrow hint using hlocal
  have hinit : klDiv (scheduledTrueLaw I.prior delta G K)
      (gaussianInitialization (d := d) (Real.sqrt (scheduleNoiseSq delta G K))) ≤ ENNReal.ofReal (eps^2/4) := by
    have h := vpInitialization_kl_admissible I.prior_ok (scheduleMean_pos hdelta hg K)
      (Real.sqrt_pos.mpr (scheduleNoiseSq_pos hdelta hg K))
    rw [← scheduledTrueLaw_eq_vpLaw I.prior hdelta hg K] at h
    have hv : effectiveVariance (scheduleMean delta G K) (Real.sqrt (scheduleNoiseSq delta G K)) =
        scheduleTime delta G K := by
      rw [effectiveVariance,Real.sq_sqrt (scheduleNoiseSq_pos hdelta hg K).le,schedule_effectiveVariance hdelta hg]
    rw [hv] at h
    apply h.trans (ENNReal.ofReal_le_ofReal _)
    exact (calibrated_initialization_bound hC1 hD hd hdelta hdelta1 he he1).trans
      (backup_initial_error_allocation hC)
  have hfrac : (∑ k : Fin K,
      (scheduleTime delta G (k.val+1)-scheduleTime delta G k.val)/scheduleTime delta G k.val) ≤
        scheduleSumConstant C*backupLog d delta eps := by
    simp_rw [schedule_fractional_increment hdelta hg]
    have h := calibrated_fractional_sum_le hC1 hD hd hdelta hdelta1 he he1
    change (∑ k ∈ Finset.range K, scheduleEta delta G k/scheduleNoiseSq delta G k) ≤ _ at h
    rw [scheduleEta_sum hdelta hg] at h
    simpa [div_eq_mul_inv] using h
  have hreal : (∑ k : Fin K, backupLocalConstant*(tau+
      ((scheduleTime delta G (k.val+1)-scheduleTime delta G k.val)/scheduleTime delta G k.val)*esc^2)) ≤
        backupLocalConstant*(K : ℝ)*tau+backupLocalConstant*esc^2*scheduleSumConstant C*backupLog d delta eps := by
    calc
      _ = ∑ k : Fin K, (backupLocalConstant*tau+(backupLocalConstant*esc^2)*
          ((scheduleTime delta G (k.val+1)-scheduleTime delta G k.val)/scheduleTime delta G k.val)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = backupLocalConstant*(K : ℝ)*tau+(backupLocalConstant*esc^2)*
          (∑ k : Fin K, (scheduleTime delta G (k.val+1)-scheduleTime delta G k.val)/scheduleTime delta G k.val) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [← Finset.mul_sum]
        ring
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ backupLocalConstant*esc^2)
        nlinarith
  have hbudget : backupLocalConstant*(K : ℝ)*tau+
      backupLocalConstant*esc^2*scheduleSumConstant C*backupLog d delta eps ≤ eps^2/2 := by
    have hi := backup_ideal_error_allocation eps K
    have hs := backup_score_error_allocation hC1 (backupLog_bounds hd hdelta hdelta1 he he1).1 he hesc0 hesc
    change backupLocalConstant*(K : ℝ)*tau ≤ eps^2/4 at hi
    linarith
  have hsum : (∑ k : Fin K, ∫⁻ y, c k y ∂scheduledTrueLaw I.prior delta G (k.val+1)) ≤
      ENNReal.ofReal (eps^2/2) := by
    calc
      _ ≤ ∑ k : Fin K, ENNReal.ofReal (backupLocalConstant*(tau+
          ((scheduleTime delta G (k.val+1)-scheduleTime delta G k.val)/scheduleTime delta G k.val)*esc^2)) :=
        Finset.sum_le_sum (fun k _ => hint k)
      _ = ENNReal.ofReal (∑ k : Fin K, backupLocalConstant*(tau+
          ((scheduleTime delta G (k.val+1)-scheduleTime delta G k.val)/scheduleTime delta G k.val)*esc^2)) := by
        symm
        apply ENNReal.ofReal_sum_of_nonneg
        intro k _
        rw [schedule_fractional_increment hdelta hg]
        have htp : 0 < tau := ht.1
        positivity
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hreal.trans hbudget)
  have hchain := scheduledScoreAlgorithm_kl_le I.prior delta (calibratedTerminal C d eps) G backupClipping
    hdelta hg (by norm_num [backupClipping]) I.oracle I.measurable_oracle c hc hrow
  apply hchain.trans
  calc
    _ ≤ ENNReal.ofReal (eps^2/4)+ENNReal.ofReal (eps^2/2) := add_le_add hinit hsum
    _ = ENNReal.ofReal (eps^2/4+eps^2/2) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg eps])

end DiffusionLower.Backup
