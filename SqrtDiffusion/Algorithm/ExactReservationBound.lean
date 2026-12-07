import SqrtDiffusion.Parameters.ReservationScaleBounds
import SqrtDiffusion.Algorithm.ExactStoppingForest

/-! # The actual exact-grid potential reservation is below the source W

The original geometric count is substituted at the original squared fine scale.
Constants are fixed first, and the shift ranges over the entire closed interval.
The only additional premise is the approved transparent constants inequality.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm
open Parameters
variable {c : Constants} {data : ProblemData}
variable (s : ExactSchedule c data) (hc : FullReservationCalibration c)
variable (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC)

include hc in
theorem exactPotential_count_lt_calibrated :
    (Fintype.card (ExactPotentialAddress s x hx0 hx1) : ℝ) <
      s.common.d2 * s.common.L1 ^ (4 * c.CL2 + 2) := by
  let D := s.common.uMax - s.common.uMin
  let B := c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8
  let S := s.common.d2 * s.common.L1 ^ (4 * c.CL2)
  have hS : 1 ≤ S := s.reservation_fine_density_ge_one
  have hD : D ≤ B * s.common.L1 := s.common.reservation_window_le_linear
  have hL : 1 ≤ s.common.L1 := s.common.one_lt_L1.le
  have hB : 4 * B + 6 ≤ s.common.L1 := s.common.reservation_coefficient_le_L1 hc
  have h0 := exactPotential_count_lt s x hx0 hx1
  have he : 4 * (D + s.hC) / s.hF + 2 = 4 * (D + s.hC) * S + 2 := by
    rw [div_eq_mul_one_div, s.reservation_inv_hF_pow]
  change (Fintype.card (ExactPotentialAddress s x hx0 hx1) : ℝ) <
    4 * (D + s.hC) / s.hF + 2 at h0
  rw [he] at h0
  have h1 : 4 * (D + s.hC) * S + 2 ≤ (4 * D + 6) * S := by
    have hm := mul_le_mul_of_nonneg_right s.hC_lt_one.le (show 0 ≤ S by linarith)
    nlinarith
  have h2 : (4 * D + 6) * S ≤ (4 * B + 6) * s.common.L1 * S := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  have h3 : (4 * B + 6) * s.common.L1 * S ≤ s.common.L1 ^ 2 * S := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hB s.common.L1_pos.le]
  have h4 : s.common.L1 ^ 2 * S = s.common.d2 * s.common.L1 ^ (4 * c.CL2 + 2) := by
    dsimp [S]
    rw [pow_add]
    ring
  exact h0.trans_le (h1.trans (h2.trans (h3.trans_eq h4)))

include hc in
theorem exactPotential_reservation_lt_base :
    s.common.localAllowance * (Fintype.card (ExactPotentialAddress s x hx0 hx1) : ℝ) <
      s.common.d2 * s.common.L1 ^ c.CW := by
  have h := mul_lt_mul_of_pos_left (exactPotential_count_lt_calibrated s hc x hx0 hx1)
    s.common.localAllowance_pos
  have he : s.common.localAllowance * (s.common.d2 * s.common.L1 ^ (4 * c.CL2 + 2)) =
      s.common.d2 * s.common.L1 ^ (c.Cloc + 4 * c.CL2 + 2) := by
    rw [Common.localAllowance, show c.Cloc + 4 * c.CL2 + 2 = c.Cloc + (4 * c.CL2 + 2) by omega,
      pow_add]
    rw [show s.common.constants.Cloc = c.Cloc from rfl]
    ring
  rw [he] at h
  exact h.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.common.one_lt_L1.le hc.1)
    s.common.d2_pos.le)

include hc in
theorem exactPotential_reservation_lt_W :
    s.common.localAllowance * (Fintype.card (ExactPotentialAddress s x hx0 hx1) : ℝ) <
      (s.common.W : ℝ) :=
  (exactPotential_reservation_lt_base s hc x hx0 hx1).trans_le s.common.W_bounds.1

/-- An earlier constants record is calibrated before the universally quantified
problem data, exact schedule and original shift. All scales are recomputed. -/
theorem calibratedFullReservation_bounds (earlier : Constants)
    (data : ProblemData) (s : ExactSchedule (calibrateFullReservation earlier) data)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) :
    (Fintype.card (ExactPotentialAddress s x hx0 hx1) : ℝ) <
      s.common.d2 * s.common.L1 ^ (4 * (calibrateFullReservation earlier).CL2 + 2) ∧
    s.common.localAllowance * (Fintype.card (ExactPotentialAddress s x hx0 hx1) : ℝ) <
      s.common.d2 * s.common.L1 ^ (calibrateFullReservation earlier).CW ∧
    s.common.localAllowance * (Fintype.card (ExactPotentialAddress s x hx0 hx1) : ℝ) <
      (s.common.W : ℝ) := by
  have hc := calibrateFullReservation_calibrated earlier
  exact ⟨exactPotential_count_lt_calibrated s hc x hx0 hx1,
    exactPotential_reservation_lt_base s hc x hx0 hx1,
    exactPotential_reservation_lt_W s hc x hx0 hx1⟩

end SqrtDiffusion.Algorithm
