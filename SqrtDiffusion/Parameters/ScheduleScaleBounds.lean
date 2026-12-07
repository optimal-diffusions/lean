import SqrtDiffusion.Parameters.Schedules

/-! # Elementary direct-schedule scale bounds

These bounds use only the existing numerical ranges in `Constants` and
`ProblemData`; they add no analytic compatibility or root-existence assumption.
The predecessor `Schedules` module remains unchanged.

The proof reuses Mathlib's `Real.lt_log_one_add_of_pos`, `Real.log_lt_log`,
`one_lt_pow₀`, and `Real.sqrt_lt_sqrt`, searched in the pinned revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. No new import or external port is needed.
-/

namespace SqrtDiffusion.Parameters

namespace Common

/-- The source ranges imply that the logarithm's argument is strictly above eight. -/
theorem eight_lt_logArgument (p : Common) :
    8 < p.problem.d / (Real.sqrt p.problem.delta * p.problem.xi) := by
  have hd : (2 : ℝ) ≤ p.problem.d := by exact_mod_cast p.problem.two_le_d
  have hs : 0 < Real.sqrt p.problem.delta := Real.sqrt_pos.2 p.problem.delta_pos
  have hs1 : Real.sqrt p.problem.delta ≤ 1 := by
    simpa using Real.sqrt_le_sqrt p.problem.delta_le_one
  have hm : Real.sqrt p.problem.delta * p.problem.xi ≤ p.problem.xi := by
    simpa using mul_le_mul_of_nonneg_right hs1 p.problem.xi_pos.le
  apply (lt_div_iff₀ (mul_pos hs p.problem.xi_pos)).2
  linarith [p.problem.xi_lt_quarter]

/-- In particular the logarithmic scale is strictly above one. -/
theorem one_lt_L0 (p : Common) : 1 < p.L0 := by
  have hlog8 : 1 < Real.log 8 := by
    have h := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 7)
    norm_num at h
    linarith
  exact hlog8.trans (Real.log_lt_log (by norm_num) p.eight_lt_logArgument)

theorem one_lt_L1 (p : Common) : 1 < p.L1 := by
  have hm : p.L0 ≤ p.constants.CL1 * p.L0 := by
    simpa using mul_le_mul_of_nonneg_right p.constants.one_le_CL1 p.L0_pos.le
  exact p.one_lt_L0.trans_le hm

theorem one_lt_L2 (p : Common) : 1 < p.L2 :=
  one_lt_pow₀ p.one_lt_L1 (Nat.ne_zero_of_lt p.constants.one_le_CL2)

theorem one_lt_d1 (p : Common) : 1 < p.d1 := by
  have := p.problem.one_le_dstar
  have := p.L1_pos
  unfold d1
  linarith

theorem one_lt_d2 (p : Common) : 1 < p.d2 := by
  have := p.one_lt_L2
  have := p.one_lt_d1
  unfold d2
  nlinarith

end Common

namespace ExactSchedule

variable {c : Constants} {data : ProblemData}

/-- Every direct exact-schedule coarse step is strictly shorter than one. -/
theorem hC_lt_one (p : ExactSchedule c data) : p.hC < 1 := by
  have hs : 1 < Real.sqrt p.common.d2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) p.common.one_lt_d2
  have hp : 1 < p.common.L2 ^ 2 := one_lt_pow₀ p.common.one_lt_L2 (by decide)
  have hd : 1 < p.common.L2 ^ 2 * Real.sqrt p.common.d2 := by nlinarith
  unfold hC
  exact (div_lt_one (by positivity)).2 hd

/-- The exact schedule's squaring relation makes the fine scale strictly smaller. -/
theorem hF_lt_hC (p : ExactSchedule c data) : p.hF < p.hC := by
  rw [p.hF_eq_hC_sq]
  nlinarith [p.hC_pos, p.hC_lt_one]

end ExactSchedule

end SqrtDiffusion.Parameters
