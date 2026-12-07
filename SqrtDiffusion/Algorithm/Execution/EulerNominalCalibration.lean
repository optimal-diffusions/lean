import SqrtDiffusion.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.Algorithm.Execution.CoarsePrefixSchedule

/-! # Direct-source scalar calibration for the actual Euler density budget

All margins follow from the existing legal coarse width and fixed calibration.
No opaque density-allowance hypothesis is added to the source wrapper. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Parameters

theorem eulerNominal_exp_margin {h : ℝ} (hh : 0 ≤ h) (hu : 3 * h ≤ Real.log 2) :
    Real.exp (3 * h) - 1 ≤ 6 * h := by
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    exact this
  have ha : 0 ≤ 3 * h := by positivity
  have he : 0 ≤ Real.exp (3 * h) - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha)
  have hb := Real.abs_exp_sub_one_le (x := 3 * h)
    (by rw [abs_of_nonneg ha]; exact hu.trans hl)
  rw [abs_of_nonneg ha, abs_of_nonneg he] at hb
  linarith

theorem eulerNominal_hC_identity {c : Constants} {data : ProblemData} (p : ExactSchedule c data) :
    p.hC ^ 2 * p.common.d1 = 1 / p.common.L2 ^ 5 := by
  have hs := Real.sq_sqrt p.common.d2_pos.le
  have hn := ne_of_gt (Real.sqrt_pos.2 p.common.d2_pos)
  have hl := ne_of_gt p.common.L2_pos
  unfold ExactSchedule.hC
  field_simp
  change p.common.d2 = _
  exact hs.symm

theorem eulerNominal_step_squares {c : Constants} {data : ProblemData} (p : ExactSchedule c data)
    {h : ℝ} (hlo : p.hF < h) (hhi : h ≤ p.hC) :
    h ^ 2 * p.common.d1 ≤ 1 / p.common.L2 ^ 5 ∧
      h ^ 2 * (p.tolerance h) ^ 2 = 1 / p.common.L2 ^ 8 := by
  have hh := p.hF_pos.trans hlo
  constructor
  · rw [← eulerNominal_hC_identity p]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hhi 2) p.common.d1_pos.le
  · have he := p.step_mul_tolerance_eq hh hlo.le
    calc
      _ = (h * p.tolerance h) ^ 2 := by ring
      _ = (1 / p.common.L2 ^ 4) ^ 2 := by rw [he]
      _ = _ := by field_simp

theorem eulerNominal_numerical_bound {x : ℝ} (hx : 8 ≤ x) :
    9216 / x ^ 5 + 162 / x ^ 8 ≤ 1 := by
  have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hx 5
  have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hx 8
  have ha : 9216 / x ^ 5 ≤ 9216 / 8 ^ 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
  have hb : 162 / x ^ 8 ≤ 162 / 8 ^ 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h8
  norm_num at ha hb
  linarith

theorem eulerNominal_source_budget_le_fraction {c : Constants} {data : ProblemData}
    (p : ExactSchedule c data) (hc : FullReservationCalibration c)
    {h : ℝ} (hlo : p.hF < h) (hhi : h ≤ p.hC) :
    eulerNominalBudget h (16 * p.common.d1) (p.tolerance h) ≤
      9216 / p.common.L2 ^ 5 + 162 / p.common.L2 ^ 8 := by
  have hh := p.hF_pos.trans hlo
  have he := eulerNominal_exp_margin hh.le (p.prefix_three_h_le_log_two hc hhi)
  have hen : 0 ≤ Real.exp (3 * h) - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hes : (Real.exp (3 * h) - 1) ^ 2 ≤ (6 * h) ^ 2 := pow_le_pow_left₀ hen he 2
  have hd := p.common.d1_pos
  have hp : 0 ≤ 32 * (16 * p.common.d1) + 9 * (p.tolerance h) ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_right hes hp
  have hs := eulerNominal_step_squares p hlo hhi
  calc
    _ ≤ 9216 * (h ^ 2 * p.common.d1) + 162 * (h ^ 2 * (p.tolerance h) ^ 2) := by
      unfold eulerNominalBudget
      nlinarith [hm]
    _ ≤ 9216 * (1 / p.common.L2 ^ 5) + 162 * (1 / p.common.L2 ^ 8) := by
      rw [hs.2]
      exact add_le_add (mul_le_mul_of_nonneg_left hs.1 (by norm_num : (0 : ℝ) ≤ 9216)) le_rfl
    _ = _ := by ring

theorem eulerNominal_source_budget_le_one {c : Constants} {data : ProblemData}
    (p : ExactSchedule c data) (hc : FullReservationCalibration c)
    {h : ℝ} (hlo : p.hF < h) (hhi : h ≤ p.hC) :
    eulerNominalBudget h (16 * p.common.d1) (p.tolerance h) ≤ 1 :=
  (eulerNominal_source_budget_le_fraction p hc hlo hhi).trans
    (eulerNominal_numerical_bound (p.common.prefix_eight_le_L2 hc))

end SqrtDiffusion.Algorithm.Execution
