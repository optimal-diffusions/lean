import DiffusionLower.Backup.ScheduleCalibration

/-!
# Absolute numeric choices for the backup construction

These are scalar suppliers for the separately proved local and chain bounds.
They do not assert a local accuracy estimate or final sampling feasibility.
The exact reviewed route is `BACKUP-FINAL-CALIBRATION-CONTRACT.md`.
-/

noncomputable section
open Filter

namespace DiffusionLower.Backup

def backupClipping : ℝ := 1
def backupLocalConstant : ℝ := 100*Real.exp 6
def backupStepCountFactor : ℝ := 1+2*Real.exp 2
def backupClipPower (tau : ℝ) : ℝ := 8+Real.log (16/tau)
def backupTolerance (eps : ℝ) (K : ℕ) : ℝ := eps^2/(4*backupLocalConstant*((K : ℝ)+1))
def backupCalibrationEnvelope (C : ℝ) : ℝ :=
  8+Real.log (64*backupLocalConstant)+scheduleToleranceLogConstant C

theorem backupLocalConstant_pos : 0 < backupLocalConstant := by unfold backupLocalConstant; positivity
theorem backupStepCountFactor_pos : 0 < backupStepCountFactor := by unfold backupStepCountFactor; positivity

theorem backupLocalConstant_ge_one : 1 ≤ backupLocalConstant := by
  have h : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  unfold backupLocalConstant
  linarith

theorem backupLocalConstant_dominates :
    4+32*Real.exp 6 ≤ backupLocalConstant ∧ 48*Real.exp 6 ≤ backupLocalConstant ∧
      48*Real.exp 6+32*Real.exp 2+Real.exp 4 ≤ backupLocalConstant := by
  have h1 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have h2 : Real.exp 2 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
  have h4 : Real.exp 4 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
  unfold backupLocalConstant
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Both normalized score terms share one advertised multiplier after integration. -/
theorem backupLocalConstant_dominates_combined_score :
    96*Real.exp 6+32*Real.exp 2+Real.exp 4 ≤ backupLocalConstant := by
  have hx : 3 ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    norm_num at h
    exact h
  have h4 : Real.exp 4 = (Real.exp 2)^2 := by
    simpa only [show (2 : ℕ) * (2 : ℝ) = 4 by norm_num] using Real.exp_nat_mul (2 : ℝ) 2
  have h6 : Real.exp 6 = (Real.exp 2)^3 := by
    simpa only [show (3 : ℕ) * (2 : ℝ) = 6 by norm_num] using Real.exp_nat_mul (2 : ℝ) 3
  have hpoly : 0 ≤ 4*(Real.exp 2)^2-Real.exp 2-32 := by
    nlinarith [sq_nonneg (Real.exp 2-3)]
  have hmul := mul_nonneg (Real.exp_pos 2).le hpoly
  unfold backupLocalConstant
  rw [h4,h6]
  nlinarith

theorem backupClipPower_ge_eight {tau : ℝ} (ht : 0 < tau) (ht1 : tau ≤ 1) :
    8 ≤ backupClipPower tau := by
  have hratio : 1 ≤ 16/tau := (le_div_iff₀ ht).mpr (by linarith)
  have hlog := Real.log_nonneg hratio
  unfold backupClipPower
  linarith

theorem backup_clipping_gates {ell G D : ℝ} (hell : 0 ≤ ell) (hG : 0 < G)
    (hquad : 384*ell^2 ≤ G) (hlinear : 6144*ell*D ≤ G) :
    384*ell^2/G ≤ 1 ∧ 16*(384*ell^2/G)*D ≤ ell := by
  constructor
  · exact (div_le_one hG).mpr hquad
  · apply le_of_mul_le_mul_right (a := G) _ hG
    have hm := mul_le_mul_of_nonneg_left hlinear hell
    have he : (16*(384*ell^2/G)*D)*G = 6144*ell^2*D := by field_simp; ring
    rw [he]
    nlinarith

theorem backup_power_tail_bound {tau : ℝ} (ht : 0 < tau) (ht1 : tau ≤ 1) :
    4*Real.exp (8-3*backupClipPower tau) ≤ tau^2/16 := by
  have hlog : 0 ≤ Real.log (16/tau) := Real.log_nonneg ((le_div_iff₀ ht).mpr (by linarith))
  have he : Real.exp (-2*Real.log (16/tau)) = (tau/16)^2 := by
    rw [show -2*Real.log (16/tau) = -((2 : ℕ)*Real.log (16/tau)) by norm_num,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity)]
    field_simp
  have harg : 8-3*backupClipPower tau ≤ -2*Real.log (16/tau) := by
    unfold backupClipPower
    linarith
  have h := Real.exp_le_exp.mpr harg
  rw [he] at h
  nlinarith [sq_nonneg tau]

theorem backup_clipping_error_le {tau theta D : ℝ} (ht : 0 < tau) (ht1 : tau ≤ 1)
    (hgate : 16*theta*D ≤ backupClipPower tau) :
    let Fbar := 4*Real.exp (8-4*backupClipPower tau+16*theta*D)
    Real.sqrt Fbar+Fbar ≤ tau := by
  dsimp only
  have hb : 4*Real.exp (8-4*backupClipPower tau+16*theta*D) ≤ tau^2/16 := by
    apply le_trans _ (backup_power_tail_bound ht ht1)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hs : Real.sqrt (4*Real.exp (8-4*backupClipPower tau+16*theta*D)) ≤ tau/4 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith
  have ht2 : tau^2 ≤ tau := by nlinarith
  linarith

theorem scheduleCountConstant_quadratic_bound {C : ℝ} (hC : 1 ≤ C) :
    scheduleCountConstant C+1 ≤ 14*C^2 := by
  have hlog := Real.log_le_self (by linarith : 0 ≤ C)
  have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 2*C)
  unfold scheduleCountConstant scheduleRangeConstant
  nlinarith [sq_nonneg (C-1)]

theorem scheduleToleranceLogConstant_affine_bound {C : ℝ} (hC : 1 ≤ C) :
    scheduleToleranceLogConstant C ≤ Real.log 28+2*Real.log C+6 := by
  have hp := scheduleCountConstant_ge_one hC
  have hb := scheduleCountConstant_quadratic_bound hC
  have hlog := Real.log_le_log (by linarith : 0 < 2*(scheduleCountConstant C+1))
    (by linarith : 2*(scheduleCountConstant C+1) ≤ 28*C^2)
  rw [Real.log_mul (by norm_num) (by positivity : C^2 ≠ 0),Real.log_pow] at hlog
  unfold scheduleToleranceLogConstant
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

theorem backupCalibrationEnvelope_bounds {C : ℝ} (hC : 1 ≤ C) :
    1 ≤ backupCalibrationEnvelope C ∧ backupCalibrationEnvelope C ≤
      (14+Real.log (64*backupLocalConstant)+Real.log 28)+2*Real.log C := by
  have hE : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hA : 1 ≤ backupLocalConstant := by unfold backupLocalConstant; nlinarith
  have hlogA : 0 ≤ Real.log (64*backupLocalConstant) := Real.log_nonneg (by linarith)
  have hcc := scheduleCountConstant_ge_one hC
  have hlogC : 0 ≤ Real.log (2*(scheduleCountConstant C+1)) := Real.log_nonneg (by linarith)
  have hb := scheduleToleranceLogConstant_affine_bound hC
  unfold backupCalibrationEnvelope
  constructor
  · unfold scheduleToleranceLogConstant
    linarith
  · linarith

/-- One absolute choice, proved to exist by the actual logarithm-square little-o theorem. -/
theorem exists_backupCalibrationConstant : ∃ C : ℝ, 2 ≤ C ∧
    384*(backupCalibrationEnvelope C)^2 ≤ C ∧ 6144*backupCalibrationEnvelope C ≤ C := by
  let M := 14+Real.log (64*backupLocalConstant)+Real.log 28
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (by norm_num : (0 : ℝ) < 1/98304)
  have hlarge : ∀ᶠ C : ℝ in atTop, max 2 (24576*M^2) ≤ C := eventually_ge_atTop _
  obtain ⟨C,hlarge,hsmall⟩ := (hlarge.and hsmall).exists
  have hC : 2 ≤ C := (le_max_left _ _).trans hlarge
  have hCM : 24576*M^2 ≤ C := (le_max_right _ _).trans hlarge
  have hCp : 0 < C := by linarith
  have hs : (Real.log C)^2 ≤ (1/98304 : ℝ)*C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log C)),id_eq,abs_of_pos hCp] using hsmall
  obtain ⟨hH,hHb⟩ := backupCalibrationEnvelope_bounds (show 1 ≤ C by linarith)
  change backupCalibrationEnvelope C ≤ M+2*Real.log C at hHb
  have hHs : (backupCalibrationEnvelope C)^2 ≤ (M+2*Real.log C)^2 :=
    (sq_le_sq₀ (by linarith : 0 ≤ backupCalibrationEnvelope C) (by linarith : 0 ≤ M+2*Real.log C)).mpr hHb
  have hpoly : (M+2*Real.log C)^2 ≤ 2*M^2+8*(Real.log C)^2 := by
    nlinarith [sq_nonneg (M-2*Real.log C)]
  have hstrong : 6144*(backupCalibrationEnvelope C)^2 ≤ C := by nlinarith
  refine ⟨C,hC,?_,?_⟩
  · nlinarith [sq_nonneg (backupCalibrationEnvelope C)]
  · nlinarith [sq_nonneg (backupCalibrationEnvelope C-1)]

theorem backupTolerance_bounds {eps : ℝ} (he : 0 < eps) (he1 : eps ≤ 1) (K : ℕ) :
    0 < backupTolerance eps K ∧ backupTolerance eps K ≤ 1 := by
  have hA := backupLocalConstant_ge_one
  have hk : 1 ≤ (K : ℝ)+1 := by have h := Nat.cast_nonneg (α := ℝ) K; linarith
  have hden : 1 ≤ 4*backupLocalConstant*((K : ℝ)+1) := by nlinarith
  unfold backupTolerance
  constructor
  · positivity
  · exact (div_le_one (by positivity)).mpr (by nlinarith)

theorem backupClipPower_tolerance_identity {eps : ℝ} (he : 0 < eps) (K : ℕ) :
    backupClipPower (backupTolerance eps K) =
      8+Real.log (64*backupLocalConstant)+Real.log (((K : ℝ)+1)/eps^2) := by
  have hA := backupLocalConstant_pos
  have heq : 16/backupTolerance eps K =
      (64*backupLocalConstant)*(((K : ℝ)+1)/eps^2) := by
    unfold backupTolerance
    field_simp
    ring
  rw [backupClipPower,heq,Real.log_mul (by positivity) (by positivity)]
  ring

theorem calibrated_backupClipPower_le {C D d delta eps : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hDd : D ≤ d) (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (he : 0 < eps) (he1 : eps ≤ 1) :
    backupClipPower (backupTolerance eps
      (scheduleCount delta (calibratedTerminal C d eps) (calibratedG C D d delta eps))) ≤
      backupCalibrationEnvelope C*backupLog d delta eps := by
  have hL := (backupLog_bounds hd hdelta hdelta1 he he1).1
  have hA : 0 ≤ 8+Real.log (64*backupLocalConstant) := by
    have h := Real.log_nonneg (show 1 ≤ 64*backupLocalConstant by
      have hh := backupLocalConstant_ge_one; linarith)
    linarith
  have hscale := le_mul_of_one_le_right hA hL
  have hlog := calibrated_tolerance_log_le hC hD hDd hd hdelta hdelta1 he he1
  dsimp only at hlog
  rw [backupClipPower_tolerance_identity he]
  unfold backupCalibrationEnvelope
  nlinarith

theorem backup_gates_of_envelope {C D L ell : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hell : 0 ≤ ell) (hbound : ell ≤ backupCalibrationEnvelope C*L)
    (hquad : 384*(backupCalibrationEnvelope C)^2 ≤ C)
    (hlinear : 6144*backupCalibrationEnvelope C ≤ C) :
    384*ell^2 ≤ C*(D+L)*L ∧ 6144*ell*D ≤ C*(D+L)*L := by
  have hbound0 : 0 ≤ backupCalibrationEnvelope C*L := hell.trans hbound
  have hsq := (sq_le_sq₀ hell hbound0).mpr hbound
  have hquad' := mul_le_mul_of_nonneg_right hquad (sq_nonneg L)
  have hlinear' := mul_le_mul_of_nonneg_right hlinear (mul_nonneg hL hD)
  have hextra := mul_nonneg (mul_nonneg hC hD) hL
  have hextra' := mul_nonneg hC (sq_nonneg L)
  have hellD := mul_le_mul_of_nonneg_right hbound hD
  constructor <;> nlinarith

theorem backup_ideal_error_allocation (eps : ℝ) (K : ℕ) :
    backupLocalConstant*(K : ℝ)*backupTolerance eps K ≤ eps^2/4 := by
  have hA := backupLocalConstant_pos
  have ht : 0 ≤ backupTolerance eps K := by unfold backupTolerance; positivity
  calc
    _ ≤ backupLocalConstant*((K : ℝ)+1)*backupTolerance eps K :=
      mul_le_mul_of_nonneg_right (by nlinarith) ht
    _ = _ := by unfold backupTolerance; field_simp

theorem backup_initial_error_allocation {C eps : ℝ} (hC : 2 ≤ C) :
    eps^2/(2*C) ≤ eps^2/4 :=
  div_le_div_of_nonneg_left (sq_nonneg eps) (by norm_num) (by linarith)

theorem calibrated_backup_clipping_gates {C D d delta eps : ℝ} (hC : 2 ≤ C) (hD : 1 ≤ D)
    (hDd : D ≤ d) (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (he : 0 < eps) (he1 : eps ≤ 1)
    (hquad : 384*(backupCalibrationEnvelope C)^2 ≤ C)
    (hlinear : 6144*backupCalibrationEnvelope C ≤ C) :
    let G := calibratedG C D d delta eps
    let K := scheduleCount delta (calibratedTerminal C d eps) G
    let tau := backupTolerance eps K
    let ell := backupClipPower tau
    0 < tau ∧ tau ≤ 1 ∧ 2 ≤ ell ∧ 384*ell^2 ≤ G ∧ 6144*ell*D ≤ G := by
  dsimp only
  have ht := backupTolerance_bounds he he1
    (scheduleCount delta (calibratedTerminal C d eps) (calibratedG C D d delta eps))
  have hell := backupClipPower_ge_eight ht.1 ht.2
  have hL := (backupLog_bounds hd hdelta hdelta1 he he1).1
  have hbound := calibrated_backupClipPower_le (show 1 ≤ C by linarith) hD hDd hd hdelta hdelta1 he he1
  have hgates := backup_gates_of_envelope (show 0 ≤ C by linarith) (show 0 ≤ D by linarith)
    (show 0 ≤ backupLog d delta eps by linarith) (show 0 ≤ _ by linarith [hell]) hbound hquad hlinear
  exact ⟨ht.1,ht.2,by linarith,hgates⟩

theorem scheduleSumConstant_pos {C : ℝ} (hC : 1 ≤ C) : 0 < scheduleSumConstant C := by
  have h := scheduleRangeConstant_ge_five hC
  unfold scheduleSumConstant
  linarith

def backupScoreConstant (C : ℝ) : ℝ := 1/(2*Real.sqrt (backupLocalConstant*scheduleSumConstant C))

theorem backupScoreConstant_pos {C : ℝ} (hC : 1 ≤ C) : 0 < backupScoreConstant C := by
  have hA := backupLocalConstant_pos
  have hS := scheduleSumConstant_pos hC
  unfold backupScoreConstant
  positivity

theorem backup_score_error_allocation {C L eps esc : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (he : 0 < eps) (hesc0 : 0 ≤ esc) (hesc : esc ≤ backupScoreConstant C*eps/Real.sqrt L) :
    backupLocalConstant*esc^2*scheduleSumConstant C*L ≤ eps^2/4 := by
  have hA := backupLocalConstant_pos
  have hS := scheduleSumConstant_pos hC
  have hAS := mul_pos hA hS
  have hsAS := Real.sqrt_pos.mpr hAS
  have hLp : 0 < L := by linarith
  have hsL := Real.sqrt_pos.mpr hLp
  have h1 := (le_div_iff₀ hsL).mp hesc
  have h2 : 2*Real.sqrt (backupLocalConstant*scheduleSumConstant C)*(esc*Real.sqrt L) ≤ eps := by
    have hm := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 2*Real.sqrt (backupLocalConstant*scheduleSumConstant C))
    have heq : 2*Real.sqrt (backupLocalConstant*scheduleSumConstant C)*(backupScoreConstant C*eps) = eps := by
      unfold backupScoreConstant
      field_simp
    rwa [heq] at hm
  have hs := (sq_le_sq₀ (by positivity : 0 ≤
    2*Real.sqrt (backupLocalConstant*scheduleSumConstant C)*(esc*Real.sqrt L)) he.le).mpr h2
  have heq : (2*Real.sqrt (backupLocalConstant*scheduleSumConstant C)*(esc*Real.sqrt L))^2 =
      4*backupLocalConstant*scheduleSumConstant C*esc^2*L := by
    simp only [mul_pow,Real.sq_sqrt hAS.le,Real.sq_sqrt hLp.le]
    ring
  rw [heq] at hs
  nlinarith

theorem calibrated_count_with_step_factor_le {C D d delta eps : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1) :
    (scheduleCount delta (calibratedTerminal C d eps) (calibratedG C D d delta eps) : ℝ)*backupStepCountFactor ≤
      (scheduleCountConstant C*backupStepCountFactor)*(D+backupLog d delta eps)*backupLog d delta eps^2 := by
  have h := mul_le_mul_of_nonneg_right (calibrated_count_le hC hD hd hdelta hdelta1 he he1)
    backupStepCountFactor_pos.le
  convert h using 1
  ring

theorem backup_final_count_constant_pos {C : ℝ} (hC : 1 ≤ C) :
    0 < scheduleCountConstant C*backupStepCountFactor :=
  mul_pos (by have h := scheduleCountConstant_ge_one hC; linarith) backupStepCountFactor_pos

theorem calibratedG_ge_four {C D d delta eps : ℝ} (hC : 2 ≤ C) (hD : 1 ≤ D)
    (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1) :
    4 ≤ calibratedG C D d delta eps := by
  have hL := (backupLog_bounds hd hdelta hdelta1 he he1).1
  have hprod : 4 ≤ C*(D+backupLog d delta eps) := by nlinarith
  exact hprod.trans (le_mul_of_one_le_right (by linarith) hL)

theorem calibrated_increment_lt_current {C D d delta eps : ℝ} (hC : 2 ≤ C) (hD : 1 ≤ D)
    (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1)
    (k : ℕ) :
    scheduleTime delta (calibratedG C D d delta eps) (k+1)-
      scheduleTime delta (calibratedG C D d delta eps) k <
        scheduleTime delta (calibratedG C D d delta eps) k := by
  have hg4 := calibratedG_ge_four hC hD hd hdelta hdelta1 he he1
  have hg1 : 1 ≤ calibratedG C D d delta eps := by linarith
  have ht := scheduleTime_pos hdelta hg1 k
  have hfrac := schedule_fractional_increment hdelta hg1 k
  have hsmall : 1/calibratedG C D d delta eps < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  rw [← hfrac] at hsmall
  exact (div_lt_one ht).mp hsmall

end DiffusionLower.Backup
