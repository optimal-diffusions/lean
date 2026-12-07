import SqrtDiffusion.Parameters.FullReservationCalibration
import SqrtDiffusion.Parameters.ReservationLogBounds

/-! # Direct fine-scale identity and explicit coefficient absorption -/

namespace SqrtDiffusion.Parameters

namespace Common

theorem reservation_CL1_le_L1 (p : Common) : p.constants.CL1 ≤ p.L1 := by
  have h := mul_le_mul_of_nonneg_left p.one_lt_L0.le
    (show 0 ≤ p.constants.CL1 by linarith [p.constants.one_le_CL1])
  simpa [L1] using h

theorem reservation_coefficient_le_L1 (p : Common)
    (hc : FullReservationCalibration p.constants) :
    4 * (p.constants.CT + (p.constants.CL2 : ℝ) + (p.constants.CW : ℝ) + 8) + 6 ≤ p.L1 := by
  have hT := p.constants.one_le_CT
  have h2 : (0 : ℝ) ≤ p.constants.CL2 := by positivity
  have hW : (0 : ℝ) ≤ p.constants.CW := by positivity
  have h := hc.2
  linarith [p.reservation_CL1_le_L1]

end Common

namespace ExactSchedule
variable {c : Constants} {data : ProblemData}

theorem reservation_inv_hF (s : ExactSchedule c data) :
    1 / s.hF = s.common.L2 ^ 4 * s.common.d2 := by
  have hs := Real.sq_sqrt s.common.d2_pos.le
  have hne : Real.sqrt s.common.d2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 s.common.d2_pos)
  unfold hF hC
  field_simp [ne_of_gt s.common.L2_pos, hne]
  nlinarith [sq_nonneg (s.common.L2 ^ 2)]

theorem reservation_inv_hF_pow (s : ExactSchedule c data) :
    1 / s.hF = s.common.d2 * s.common.L1 ^ (4 * c.CL2) := by
  rw [s.reservation_inv_hF, Common.L2, ← pow_mul]
  change s.common.L1 ^ (c.CL2 * 4) * s.common.d2 = _
  rw [Nat.mul_comm c.CL2 4, mul_comm]

theorem reservation_fine_density_ge_one (s : ExactSchedule c data) :
    1 ≤ s.common.d2 * s.common.L1 ^ (4 * c.CL2) := by
  have hp : (1 : ℝ) ≤ s.common.L1 ^ (4 * c.CL2) := one_le_pow₀ s.common.one_lt_L1.le
  nlinarith [s.common.one_lt_d2]

end ExactSchedule
end SqrtDiffusion.Parameters
