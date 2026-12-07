import SqrtDiffusion.Algorithm.Execution.CoarsePrefixProbability
import SqrtDiffusion.Algorithm.Execution.FinePredictorDomain

/-! # All test scalar guards follow from the already calibrated source schedule -/
noncomputable section
namespace SqrtDiffusion.Parameters.Common

theorem prefix_eight_le_L2 (p : Common) (hc : FullReservationCalibration p.constants) : 8 ≤ p.L2 := by
  have h1 := p.reservation_CL1_le_L1
  have h2 : p.L1 ≤ p.L2 := le_self_pow₀ p.one_lt_L1.le (Nat.ne_zero_of_lt p.constants.one_le_CL2)
  have hC := hc.2
  have hT := p.constants.one_le_CT
  have hW : (0 : ℝ) ≤ p.constants.CW := by positivity
  have hL : (0 : ℝ) ≤ p.constants.CL2 := by positivity
  linarith

theorem prefix_large_L2_cube (p : Common) (hc : FullReservationCalibration p.constants) : 440 ≤ p.L2 ^ 3 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) (p.prefix_eight_le_L2 hc) 3
  norm_num at h
  linarith

end SqrtDiffusion.Parameters.Common
namespace SqrtDiffusion.Parameters.ExactSchedule
variable {c : Constants} {data : ProblemData}

theorem prefix_hC_le (p : ExactSchedule c data) : p.hC ≤ 1 / p.common.L2 ^ 2 := by
  have hs : 1 ≤ Real.sqrt p.common.d2 := by
    simpa using Real.sqrt_le_sqrt p.common.one_lt_d2.le
  unfold hC
  exact one_div_le_one_div_of_le (pow_pos p.common.L2_pos 2)
    (by nlinarith [pow_pos p.common.L2_pos 2])

theorem prefix_three_h_le_log_two (p : ExactSchedule c data)
    (hc : FullReservationCalibration c) {h : ℝ} (hh : h ≤ p.hC) : 3 * h ≤ Real.log 2 := by
  have hL := p.common.prefix_eight_le_L2 hc
  have hpow : (64 : ℝ) ≤ p.common.L2 ^ 2 := by nlinarith
  have hb : h ≤ 1 / 64 := hh.trans (p.prefix_hC_le.trans
    (one_div_le_one_div_of_le (by norm_num) hpow))
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    have hl := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1)
    norm_num at hl
    linarith
  linarith

theorem prefix_precision_le_tolerance (p : ExactSchedule c data) {h : ℝ}
    (hlo : p.hF < h) (hhi : h ≤ p.hC) : 1 / p.common.L2 ^ 2 ≤ p.tolerance h := by
  have hh := p.hF_pos.trans hlo
  have hb := hhi.trans p.prefix_hC_le
  have hp := pow_pos p.common.L2_pos 2
  have hmul : p.common.L2 ^ 2 * h ≤ 1 := by
    have := (le_div_iff₀ hp).mp hb
    nlinarith
  have hden : p.common.L2 ^ 4 * h ≤ p.common.L2 ^ 2 := by
    calc
      _ = p.common.L2 ^ 2 * (p.common.L2 ^ 2 * h) := by ring
      _ ≤ p.common.L2 ^ 2 * 1 := mul_le_mul_of_nonneg_left hmul hp.le
      _ = _ := mul_one _
  simp only [tolerance, localTolerance, max_eq_left hlo.le]
  exact one_div_le_one_div_of_le (mul_pos (pow_pos p.common.L2_pos 4) hh) hden

/-- Precision delta here is 1/L2², not the problem's smoothing variance. -/
theorem prefix_test_guards (p : ExactSchedule c data) (hc : FullReservationCalibration c)
    {h : ℝ} (hlo : p.hF < h) (hhi : h ≤ p.hC) :
    0 ≤ h ∧ 3 * h ≤ Real.log 2 ∧ 0 < 1 / p.common.L2 ^ 2 ∧ 1 / p.common.L2 ^ 2 ≤ 1 ∧
      1 / p.common.L2 ^ 2 ≤ p.tolerance h ∧ 0 < p.common.L2⁻¹ ∧
      220 * h * p.tolerance h ≤ p.common.L2⁻¹ / 2 := by
  have hh := p.hF_pos.trans hlo
  refine ⟨hh.le, p.prefix_three_h_le_log_two hc hhi, one_div_pos.mpr (pow_pos p.common.L2_pos 2), ?_,
    p.prefix_precision_le_tolerance hlo hhi, inv_pos.mpr p.common.L2_pos, ?_⟩
  · exact (div_le_one (pow_pos p.common.L2_pos 2)).mpr (one_le_pow₀ p.common.one_lt_L2.le)
  · exact Tests.exactMixedTime_direct_schedule_margin h (p.tolerance h) p.common.L2 p.common.L2_pos
      (p.step_mul_tolerance_eq hh hlo.le) (p.common.prefix_large_L2_cube hc)

end SqrtDiffusion.Parameters.ExactSchedule
