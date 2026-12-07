import SqrtDiffusion.Algorithm.Execution.FineEulerNominal
import SqrtDiffusion.Algorithm.Execution.EulerNominalCalibration

/-! # Exact fine-width calibration of the genuine Euler density budget -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Parameters

theorem fineEuler_exp_margin {tau : ℝ} (ht : 0 ≤ tau) (hu : tau ≤ 1) :
    Real.exp tau - 1 ≤ 2 * tau := by
  have he : 0 ≤ Real.exp tau - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have hb := Real.abs_exp_sub_one_le (x := tau) (by rwa [abs_of_nonneg ht])
  rwa [abs_of_nonneg ht, abs_of_nonneg he] at hb

theorem fineEuler_hF_identity {c : Constants} {data : ProblemData} (p : ExactSchedule c data) :
    p.hF * p.common.d1 = 1 / p.common.L2 ^ 5 :=
  eulerNominal_hC_identity p

theorem fineEuler_width_squares {c : Constants} {data : ProblemData} (p : ExactSchedule c data)
    {h : ℝ} (hh : 0 ≤ h) (hhi : h ≤ p.hF) :
    h ^ 2 * p.common.d1 ≤ 1 / p.common.L2 ^ 10 ∧
      h ^ 2 * p.common.d1 ^ 2 ≤ 1 / p.common.L2 ^ 10 := by
  have hd := p.common.d1_pos
  have hb : h * p.common.d1 ≤ 1 / p.common.L2 ^ 5 := by
    rw [← fineEuler_hF_identity p]
    exact mul_le_mul_of_nonneg_right hhi hd.le
  have hs := pow_le_pow_left₀ (mul_nonneg hh hd.le) hb 2
  have he : (1 / p.common.L2 ^ 5) ^ 2 = 1 / p.common.L2 ^ 10 := by ring
  have hsq : h ^ 2 * p.common.d1 ^ 2 ≤ 1 / p.common.L2 ^ 10 := by
    rw [he] at hs
    nlinarith [hs]
  refine ⟨?_, hsq⟩
  have hD : p.common.d1 ≤ p.common.d1 ^ 2 := by nlinarith [p.common.one_lt_d1]
  exact (mul_le_mul_of_nonneg_left hD (sq_nonneg h)).trans hsq

theorem fineEuler_numerical_bound {x : ℝ} (hx : 8 ≤ x) : 525312 / x ^ 10 ≤ 1 := by
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hx 10
  have hb := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 525312)
    (by norm_num : (0 : ℝ) < 8 ^ 10) hp
  exact hb.trans (by norm_num)

theorem fineEuler_source_budget_le_fraction {c : Constants} {data : ProblemData}
    (p : ExactSchedule c data) {tau h : ℝ} (ht : 0 ≤ tau) (hth : tau ≤ h) (hhi : h ≤ p.hF) :
    fineEulerNominalBudget tau (16 * p.common.d1) ≤ 525312 / p.common.L2 ^ 10 := by
  have hh := ht.trans hth
  have hd := p.common.d1_pos
  have htu : tau ≤ 1 := hth.trans (hhi.trans (p.hF_lt_hC.trans p.hC_lt_one).le)
  have he := fineEuler_exp_margin ht htu
  have hen : 0 ≤ Real.exp tau - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have hes := pow_le_pow_left₀ hen (he.trans (by linarith : 2 * tau ≤ 2 * h)) 2
  have hp : 0 ≤ 32 * (16 * p.common.d1) + (32 * (16 * p.common.d1)) ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_right hes hp
  have hs := fineEuler_width_squares p hh hhi
  calc
    _ ≤ 1024 * (h ^ 2 * p.common.d1) + 524288 * (h ^ 2 * p.common.d1 ^ 2) := by
      unfold fineEulerNominalBudget
      nlinarith [hm]
    _ ≤ 1024 * (1 / p.common.L2 ^ 10) + 524288 * (1 / p.common.L2 ^ 10) :=
      add_le_add (mul_le_mul_of_nonneg_left hs.1 (by norm_num))
        (mul_le_mul_of_nonneg_left hs.2 (by norm_num))
    _ = _ := by ring

theorem fineEuler_source_budget_le_one {c : Constants} {data : ProblemData}
    (p : ExactSchedule c data) (hc : FullReservationCalibration c)
    {tau h : ℝ} (ht : 0 ≤ tau) (hth : tau ≤ h) (hhi : h ≤ p.hF) :
    fineEulerNominalBudget tau (16 * p.common.d1) ≤ 1 :=
  (fineEuler_source_budget_le_fraction p ht hth hhi).trans
    (fineEuler_numerical_bound (p.common.prefix_eight_le_L2 hc))

end SqrtDiffusion.Algorithm.Execution
