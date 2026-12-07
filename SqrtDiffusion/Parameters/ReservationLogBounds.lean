import SqrtDiffusion.Parameters.ScheduleScaleBounds

/-! # Actual logarithmic window for the source full allowance

All estimates expand the original ceiling W inside T. In particular CW remains
visible in the coefficient; no logarithmic window bound is assumed. Reuses
`Real.log_mul`, `log_div`, `log_sqrt`, `log_pow`, `log_le_sub_one_of_pos`
and `log_le_log` from pinned Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
-/

namespace SqrtDiffusion.Parameters.Common

variable (p : Common)

theorem reservation_d_pos : (0 : ℝ) < p.problem.d := by
  have : (2 : ℝ) ≤ p.problem.d := by exact_mod_cast p.problem.two_le_d
  linarith

theorem reservation_one_le_d : (1 : ℝ) ≤ p.problem.d := by
  have : (2 : ℝ) ≤ p.problem.d := by exact_mod_cast p.problem.two_le_d
  linarith

theorem reservation_L0_expand :
    p.L0 = Real.log p.problem.d - Real.log p.problem.delta / 2 - Real.log p.problem.xi := by
  rw [L0, Real.log_div (ne_of_gt p.reservation_d_pos)
    (ne_of_gt (mul_pos (Real.sqrt_pos.2 p.problem.delta_pos) p.problem.xi_pos)),
    Real.log_mul (ne_of_gt (Real.sqrt_pos.2 p.problem.delta_pos)) (ne_of_gt p.problem.xi_pos),
    Real.log_sqrt p.problem.delta_pos.le]
  ring

theorem reservation_log_inputs :
    Real.log p.problem.d ≤ p.L0 ∧
    -Real.log p.problem.xi ≤ p.L0 ∧
    -Real.log p.problem.delta ≤ 2 * p.L0 := by
  have hd := Real.log_nonneg p.reservation_one_le_d
  have hx := Real.log_nonpos p.problem.xi_pos.le (show p.problem.xi ≤ 1 by
    linarith [p.problem.xi_lt_quarter])
  have hδ := Real.log_nonpos p.problem.delta_pos.le p.problem.delta_le_one
  rw [p.reservation_L0_expand]
  constructor
  · linarith
  constructor <;> linarith

theorem reservation_L0_le_L1 : p.L0 ≤ p.L1 := by
  simpa [L1] using mul_le_mul_of_nonneg_right p.constants.one_le_CL1 p.L0_pos.le

theorem reservation_log_L1_le : Real.log p.L1 ≤ p.L1 := by
  linarith [Real.log_le_sub_one_of_pos p.L1_pos]

theorem reservation_log_one_add_L1_le : Real.log (1 + p.L1) ≤ p.L1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + p.L1 by linarith [p.L1_pos])
  linarith

theorem reservation_d1_le : p.d1 ≤ p.problem.d * (1 + p.L1) := by
  have h := mul_le_mul_of_nonneg_right p.reservation_one_le_d p.L1_pos.le
  dsimp [d1]
  nlinarith [p.problem.dstar_le_d]

theorem reservation_log_d2_le :
    Real.log p.d2 ≤ ((p.constants.CL2 : ℝ) + 2) * p.L1 := by
  have h1 : Real.log p.d1 ≤ Real.log p.problem.d + Real.log (1 + p.L1) := by
    have h := Real.log_le_log p.d1_pos p.reservation_d1_le
    rwa [Real.log_mul (ne_of_gt p.reservation_d_pos)
      (ne_of_gt (show 0 < 1 + p.L1 by linarith [p.L1_pos]))] at h
  have hd := p.reservation_log_inputs.1.trans p.reservation_L0_le_L1
  have hn := mul_le_mul_of_nonneg_left p.reservation_log_L1_le
    (show (0 : ℝ) ≤ p.constants.CL2 by positivity)
  rw [d2, Real.log_mul (ne_of_gt p.L2_pos) (ne_of_gt p.d1_pos), L2, Real.log_pow]
  linarith [p.reservation_log_one_add_L1_le]

theorem reservation_one_le_base : 1 ≤ p.d2 * p.L1 ^ p.constants.CW := by
  have hp : (1 : ℝ) ≤ p.L1 ^ p.constants.CW := one_le_pow₀ p.one_lt_L1.le
  nlinarith [p.one_lt_d2]

theorem reservation_W_lt_twice :
    (p.W : ℝ) < 2 * (p.d2 * p.L1 ^ p.constants.CW) := by
  exact p.W_bounds.2.trans_le (by linarith [p.reservation_one_le_base])

theorem reservation_log_W_le :
    Real.log (p.W : ℝ) ≤ 1 + ((p.constants.CL2 : ℝ) + (p.constants.CW : ℝ) + 2) * p.L1 := by
  have hW : (0 : ℝ) < p.W := by exact_mod_cast p.W_pos
  have h := Real.log_le_log hW p.reservation_W_lt_twice.le
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (ne_of_gt (mul_pos p.d2_pos (pow_pos p.L1_pos _))),
    Real.log_mul (ne_of_gt p.d2_pos) (ne_of_gt (pow_pos p.L1_pos _)),
    Real.log_pow] at h
  have h2 : Real.log 2 ≤ (1 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    exact this
  have hp := mul_le_mul_of_nonneg_left p.reservation_log_L1_le
    (show (0 : ℝ) ≤ p.constants.CW by positivity)
  linarith [p.reservation_log_d2_le]

theorem reservation_window_expand :
    2 * (p.uMax - p.uMin) = Real.log p.constants.CT + Real.log p.problem.d +
      Real.log (p.W : ℝ) - 2 * Real.log p.problem.xi - Real.log p.problem.delta := by
  have hc : 0 < p.constants.CT := by linarith [p.constants.one_le_CT]
  have hw : (0 : ℝ) < p.W := by exact_mod_cast p.W_pos
  rw [uMax, uMin, T,
    Real.log_div (ne_of_gt (mul_pos (mul_pos hc p.reservation_d_pos) hw))
      (ne_of_gt (sq_pos_of_pos p.problem.xi_pos)),
    Real.log_mul (ne_of_gt (mul_pos hc p.reservation_d_pos)) (ne_of_gt hw),
    Real.log_mul (ne_of_gt hc) (ne_of_gt p.reservation_d_pos), Real.log_pow]
  ring

theorem reservation_window_le :
    p.uMax - p.uMin ≤
      (p.constants.CT + 1 + ((p.constants.CL2 : ℝ) + (p.constants.CW : ℝ) + 7) * p.L1) / 2 := by
  have hc : Real.log p.constants.CT ≤ p.constants.CT := by
    have := Real.log_le_sub_one_of_pos (show 0 < p.constants.CT by
      linarith [p.constants.one_le_CT])
    linarith
  have hd := p.reservation_log_inputs.1.trans p.reservation_L0_le_L1
  have hx := p.reservation_log_inputs.2.1.trans p.reservation_L0_le_L1
  have hδ : -Real.log p.problem.delta ≤ 2 * p.L1 := by
    linarith [p.reservation_log_inputs.2.2, p.reservation_L0_le_L1]
  linarith [p.reservation_window_expand, p.reservation_log_W_le]

theorem reservation_window_le_half :
    p.uMax - p.uMin ≤
      ((p.constants.CT + (p.constants.CL2 : ℝ) + (p.constants.CW : ℝ) + 8) / 2) * p.L1 := by
  have hm := mul_le_mul_of_nonneg_left p.one_lt_L1.le
    (show 0 ≤ p.constants.CT + 1 by linarith [p.constants.one_le_CT])
  nlinarith [p.reservation_window_le]

theorem reservation_window_le_linear :
    p.uMax - p.uMin ≤
      (p.constants.CT + (p.constants.CL2 : ℝ) + (p.constants.CW : ℝ) + 8) * p.L1 := by
  have hc : 0 ≤ p.constants.CT + (p.constants.CL2 : ℝ) + (p.constants.CW : ℝ) + 8 := by
    have := p.constants.one_le_CT
    positivity
  have hm := mul_nonneg hc p.L1_pos.le
  linarith [p.reservation_window_le_half]

end SqrtDiffusion.Parameters.Common
