import DiffusionLower.Backup.Schedule

/-!
# Explicit logarithmic calibration of the geometric schedule

All constants below display their dependence on the advertised multiplier C0.
Choosing a universal C0 to satisfy the still-open local clipping theorem is a
separate obligation; these scalar estimates do not assume that theorem.
-/

noncomputable section
open scoped BigOperators
namespace DiffusionLower.Backup

def backupLog (d delta eps : ℝ) : ℝ := 1+Real.log (2*d/(Real.sqrt delta*eps))
def calibratedG (C D d delta eps : ℝ) : ℝ := C*(D+backupLog d delta eps)*backupLog d delta eps
def calibratedTerminal (C d eps : ℝ) : ℝ := C*d/eps^2
def scheduleRangeConstant (C : ℝ) : ℝ := Real.log C+5
def scheduleCountConstant (C : ℝ) : ℝ := 2*C*scheduleRangeConstant C+1
def scheduleSumConstant (C : ℝ) : ℝ := 2*scheduleRangeConstant C+1
def scheduleToleranceLogConstant (C : ℝ) : ℝ :=
  Real.log (2*(scheduleCountConstant C+1))+6

theorem backupLog_expansion {d delta eps : ℝ} (hd : 0 < d) (hdelta : 0 < delta) (he : 0 < eps) :
    backupLog d delta eps = 1+Real.log 2+Real.log d-Real.log delta/2-Real.log eps := by
  unfold backupLog
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hd.ne',
    Real.log_mul (Real.sqrt_pos.mpr hdelta).ne' he.ne', Real.log_sqrt hdelta.le]
  ring

theorem backupLog_bounds {d delta eps : ℝ} (hd : 1 ≤ d) (hdelta : 0 < delta)
    (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1) :
    1 ≤ backupLog d delta eps ∧ Real.log d ≤ backupLog d delta eps ∧
      -Real.log eps ≤ backupLog d delta eps ∧ -Real.log delta/2 ≤ backupLog d delta eps := by
  have hdpos : 0 < d := by linarith
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hld := Real.log_nonneg hd
  have hle := Real.log_nonpos he.le he1
  have hlt := Real.log_nonpos hdelta.le hdelta1
  rw [backupLog_expansion hdpos hdelta he]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem scheduleRangeConstant_ge_five {C : ℝ} (hC : 1 ≤ C) : 5 ≤ scheduleRangeConstant C := by
  have h := Real.log_nonneg hC
  unfold scheduleRangeConstant
  linarith

theorem calibratedTerminal_pos {C d eps : ℝ} (hC : 1 ≤ C) (hd : 1 ≤ d) (he : 0 < eps) :
    0 < calibratedTerminal C d eps := by
  unfold calibratedTerminal
  positivity

theorem calibratedTerminal_ge_delta {C d delta eps : ℝ} (hC : 1 ≤ C) (hd : 1 ≤ d)
    (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1) :
    delta ≤ calibratedTerminal C d eps := by
  have he2 : eps^2 ≤ 1 := by nlinarith
  have hcd : 1 ≤ C*d := one_le_mul_of_one_le_of_one_le hC hd
  unfold calibratedTerminal
  apply hdelta1.trans
  exact (one_le_div (sq_pos_of_pos he)).mpr (he2.trans hcd)

theorem calibratedG_ge_one {C D d delta eps : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (he : 0 < eps) (he1 : eps ≤ 1) : 1 ≤ calibratedG C D d delta eps := by
  have hL := (backupLog_bounds hd hdelta hdelta1 he he1).1
  unfold calibratedG
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (by linarith)) hL

theorem calibrated_range_le {C d delta eps : ℝ} (hC : 1 ≤ C) (hd : 1 ≤ d)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1) :
    Real.log (calibratedTerminal C d eps/delta) ≤
      scheduleRangeConstant C * backupLog d delta eps := by
  have hcpos : 0 < C := by linarith
  have hdpos : 0 < d := by linarith
  obtain ⟨hL,hld,hle,hlt⟩ := backupLog_bounds hd hdelta hdelta1 he he1
  have hlc := Real.log_nonneg hC
  have hscale : Real.log C ≤ Real.log C*backupLog d delta eps :=
    le_mul_of_one_le_right hlc hL
  unfold calibratedTerminal scheduleRangeConstant
  rw [Real.log_div (by positivity) hdelta.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul hcpos.ne' hdpos.ne', Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith

theorem calibrated_count_le {C D d delta eps : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1) :
    (scheduleCount delta (calibratedTerminal C d eps) (calibratedG C D d delta eps) : ℝ) ≤
      scheduleCountConstant C * (D+backupLog d delta eps) * backupLog d delta eps^2 := by
  have hL := (backupLog_bounds hd hdelta hdelta1 he he1).1
  have hg := calibratedG_ge_one hC hD hd hdelta hdelta1 he he1
  have hr := calibrated_range_le hC hd hdelta hdelta1 he he1
  have ht := calibratedTerminal_ge_delta hC hd hdelta1 he he1
  have hb := scheduleCount_le hdelta ht hg
  have hgpos : 0 ≤ 2*calibratedG C D d delta eps := by linarith
  have hm := mul_le_mul_of_nonneg_left hr hgpos
  have ha : 1 ≤ (D+backupLog d delta eps)*backupLog d delta eps^2 := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (n := 2) hL)
  calc
    _ ≤ 2*calibratedG C D d delta eps*(scheduleRangeConstant C*backupLog d delta eps)+1 := by linarith
    _ ≤ _ := by
      unfold calibratedG scheduleCountConstant
      nlinarith

theorem calibrated_fractional_sum_le {C D d delta eps : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1) :
    let G := calibratedG C D d delta eps
    let K := scheduleCount delta (calibratedTerminal C d eps) G
    (∑ k ∈ Finset.range K, scheduleEta delta G k/scheduleNoiseSq delta G k) ≤
      scheduleSumConstant C*backupLog d delta eps := by
  dsimp only
  have hL := (backupLog_bounds hd hdelta hdelta1 he he1).1
  have hg := calibratedG_ge_one hC hD hd hdelta hdelta1 he he1
  have ht := calibratedTerminal_ge_delta hC hd hdelta1 he he1
  rw [scheduleEta_sum hdelta hg]
  have hb := schedule_fractional_sum_le hdelta ht hg
  rw [schedule_fractional_sum hdelta hg] at hb
  have hi : 1/calibratedG C D d delta eps ≤ 1 := (div_le_one (by linarith)).mpr hg
  have hr := calibrated_range_le hC hd hdelta hdelta1 he he1
  unfold scheduleSumConstant
  nlinarith

theorem calibrated_initialization_bound {C D d delta eps : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) (he : 0 < eps) (he1 : eps ≤ 1) :
    let G := calibratedG C D d delta eps
    let K := scheduleCount delta (calibratedTerminal C d eps) G
    d/(2*scheduleTime delta G K) ≤ eps^2/(2*C) := by
  dsimp only
  have hc : 0 < C := by linarith
  have hdp : 0 < d := by linarith
  have hg := calibratedG_ge_one hC hD hd hdelta hdelta1 he he1
  have ht := calibratedTerminal_ge_delta hC hd hdelta1 he he1
  have hb := schedule_terminal_ge hdelta ht hg
  have htp := scheduleTime_pos hdelta hg (scheduleCount delta (calibratedTerminal C d eps) (calibratedG C D d delta eps))
  apply (div_le_iff₀ (by positivity : 0 < 2*scheduleTime delta
    (calibratedG C D d delta eps) (scheduleCount delta (calibratedTerminal C d eps)
      (calibratedG C D d delta eps)))).mpr
  have hm := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ eps^2/(2*C))
  have heq : eps^2/(2*C) * calibratedTerminal C d eps = d/2 := by
    unfold calibratedTerminal
    field_simp
  rw [heq] at hm
  nlinarith

theorem scheduleCountConstant_ge_one {C : ℝ} (hC : 1 ≤ C) : 1 ≤ scheduleCountConstant C := by
  have hr := scheduleRangeConstant_ge_five hC
  unfold scheduleCountConstant
  nlinarith

theorem calibrated_tolerance_log_le {C D d delta eps : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hDd : D ≤ d) (hd : 1 ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (he : 0 < eps) (he1 : eps ≤ 1) :
    let K := scheduleCount delta (calibratedTerminal C d eps) (calibratedG C D d delta eps)
    Real.log (((K : ℝ)+1)/eps^2) ≤ scheduleToleranceLogConstant C*backupLog d delta eps := by
  let L := backupLog d delta eps
  let K := scheduleCount delta (calibratedTerminal C d eps) (calibratedG C D d delta eps)
  change Real.log (((K : ℝ)+1)/eps^2) ≤ scheduleToleranceLogConstant C*L
  obtain ⟨hL,hld,hle,hlt⟩ := backupLog_bounds hd hdelta hdelta1 he he1
  change 1 ≤ L at hL
  change Real.log d ≤ L at hld
  change -Real.log eps ≤ L at hle
  have hLp : 0 < L := by linarith
  have hDp : 0 < D+L := by linarith
  have hcp := scheduleCountConstant_ge_one hC
  have hcc : 0 < scheduleCountConstant C+1 := by linarith
  have hk := calibrated_count_le hC hD hd hdelta hdelta1 he he1
  change (K : ℝ) ≤ scheduleCountConstant C*(D+L)*L^2 at hk
  have hbase : 1 ≤ (D+L)*L^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hL)
  have hkp : (K : ℝ)+1 ≤ (scheduleCountConstant C+1)*(D+L)*L^2 := by nlinarith
  have hlogk := Real.log_le_log (by positivity : 0 < (K : ℝ)+1) hkp
  rw [Real.log_mul (mul_pos hcc hDp).ne' (sq_pos_of_pos hLp).ne',
    Real.log_mul hcc.ne' hDp.ne', Real.log_pow] at hlogk
  have hdL : D+L ≤ 2*d*L := by
    have h1 := le_mul_of_one_le_right (by linarith : 0 ≤ d) hL
    have h2 := le_mul_of_one_le_left hLp.le hd
    nlinarith
  have hlogsum := Real.log_le_log hDp hdL
  rw [Real.log_mul (by positivity : 2*d ≠ 0) hLp.ne',
    Real.log_mul (by norm_num) (by linarith : d ≠ 0)] at hlogsum
  have hlogL := Real.log_le_self hLp.le
  have hconstant : 0 ≤ Real.log (2*(scheduleCountConstant C+1)) :=
    Real.log_nonneg (by nlinarith)
  have hscale := le_mul_of_one_le_right hconstant hL
  unfold scheduleToleranceLogConstant
  rw [Real.log_div (by positivity : (K : ℝ)+1 ≠ 0) (sq_pos_of_pos he).ne', Real.log_pow]
  rw [Real.log_mul (by norm_num) hcc.ne'] at hscale ⊢
  norm_num only [Nat.cast_ofNat] at hlogk ⊢
  nlinarith

end DiffusionLower.Backup
