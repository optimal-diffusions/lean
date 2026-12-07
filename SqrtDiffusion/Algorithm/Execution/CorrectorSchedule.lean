import SqrtDiffusion.Algorithm.Execution.CorrectorDriftBatch

/-! # Original exact-schedule corrector scales

These deterministic bounds use the existing calibration and exact radius. They
do not supply simulator precision, a request-count theorem or a local allowance.
-/
noncomputable section
namespace SqrtDiffusion.Parameters.ExactSchedule
open Algorithm.Execution
variable {c : Constants} {data : ProblemData} (p : ExactSchedule c data)

theorem corrector_clock_small (hc : FullReservationCalibration c) {h : ℝ} (hh : 0 ≤ h) (hhi : h ≤ p.hC) :
    2 * p.eta * h ≤ Real.log 2 := by
  have heta : p.eta ≤ 1 := p.hC_lt_one.le
  have hbound := p.prefix_three_h_le_log_two hc hhi
  have hmul := mul_le_mul_of_nonneg_right heta hh
  nlinarith

theorem corrector_clock_bound (hc : FullReservationCalibration c) {h : ℝ} (hh : 0 < h) (hhi : h ≤ p.hC) :
    0 < correctorClock p.eta h ∧ correctorClock p.eta h ≤ 2 * h :=
  ⟨correctorClock_pos p.eta_pos hh,
    correctorClock_le_two_mul p.eta_pos hh.le (p.corrector_clock_small hc hh.le hhi)⟩

theorem corrector_radius_formula (h : ℝ) :
    p.clipRadius h = c.Cclip * Real.sqrt (p.eta * p.tolerance h) := rfl

theorem corrector_radius_dimensionless (h : ℝ) :
    (p.clipRadius h) ^ 2 * h / p.eta = c.Cclip ^ 2 * h * p.tolerance h := by
  rw [clipRadius, mul_pow, p.epsilon_sq]
  change c.Cclip ^ 2 * (p.eta * p.tolerance h) * h / p.eta = _
  field_simp [p.eta_pos.ne']

theorem corrector_radius_step_bound {h : ℝ} (hh : 0 < h) :
    (p.clipRadius h) ^ 2 * h / p.eta ≤ c.Cclip ^ 2 / p.common.L2 ^ 4 := by
  rw [p.corrector_radius_dimensionless]
  have hm := mul_le_mul_of_nonneg_left (p.step_mul_tolerance_le hh) (sq_nonneg c.Cclip)
  simpa only [mul_assoc, mul_one_div] using hm

theorem corrector_radius_clock_bound (hc : FullReservationCalibration c) {h : ℝ}
    (hh : 0 < h) (hhi : h ≤ p.hC) :
    (p.clipRadius h) ^ 2 * correctorClock p.eta h / p.eta ≤ 2 * c.Cclip ^ 2 / p.common.L2 ^ 4 := by
  have ht := mul_le_mul_of_nonneg_left (p.corrector_clock_bound hc hh hhi).2 (sq_nonneg (p.clipRadius h))
  have hd := div_le_div_of_nonneg_right ht p.eta_pos.le
  have hr := p.corrector_radius_step_bound hh
  calc
    _ ≤ (p.clipRadius h) ^ 2 * (2 * h) / p.eta := hd
    _ = 2 * ((p.clipRadius h) ^ 2 * h / p.eta) := by ring
    _ ≤ 2 * (c.Cclip ^ 2 / p.common.L2 ^ 4) := mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = _ := by ring

theorem corrector_radius_clock_absolute (hc : FullReservationCalibration c) {h : ℝ}
    (hh : 0 < h) (hhi : h ≤ p.hC) :
    (p.clipRadius h) ^ 2 * correctorClock p.eta h / p.eta ≤ 2 * c.Cclip ^ 2 := by
  apply (p.corrector_radius_clock_bound hc hh hhi).trans
  exact div_le_self (by positivity) (one_le_pow₀ p.common.one_lt_L2.le)

end SqrtDiffusion.Parameters.ExactSchedule
