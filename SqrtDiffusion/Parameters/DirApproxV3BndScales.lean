import SqrtDiffusion.Parameters.DirApproxSchedResidual

/-! # v3 boundary Euler step and last coarse scale: scalar margins under `eq:schedule`

Manuscript: `main_upper_v3_sections/predictor_approximate_scores.tex`, `lem:approximate-boundary-step`
(`eq:boundary-tolerances`) and the parameter paragraph "Final coarse intervals and predetermined boundary
intervals" of `appendix_parameters.tex`.  Plan: `docs/implementation/T5-boundary-last-coarse.md`.

For `S : DirApproxSchedData` this file defines the boundary parameters

* `bndEps = ε_b = √(d₂/2)`, `bndE = E_b = ε_b/𝔏₂`, `bndR = R_b = C_clip ε_b` (the strength is `η_b = 1/2`),

and proves the pure scalar margins used by the certificate (`DirectApprox/DirApproxV3BndCert`):

* the local posterior constants of the fine step are at most `𝔏₁` (`locA_le`, `locB_le`, `locD_le`);
* the fine scale lies deep inside the local posterior neighbourhood: `1000 h d₁ ≤ c₁` for `h ≤ h_f`;
* `E_b² = d₁/(2𝔏₂)`, `E_b √d₁ ≤ d₁`.

No analytic hypothesis occurs here.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

/-- `ε_b = √(d₂/2)`, the boundary clipping scale of `eq:boundary-tolerances`. -/
def bndEps : ℝ := Real.sqrt (S.d2 / 2)

/-- `E_b = ε_b/𝔏₂`, the boundary raw-cache allowance. -/
def bndE : ℝ := S.bndEps / S.L2

/-- `R_b = C_clip ε_b`, the boundary clipping radius. -/
def bndR : ℝ := S.c.Cclip * S.bndEps

theorem bndEps_pos : 0 < S.bndEps := Real.sqrt_pos.2 (by have := S.d2_pos; positivity)

theorem bndEps_sq : S.bndEps ^ 2 = S.d2 / 2 :=
  Real.sq_sqrt (by have := S.d2_pos; positivity)

theorem bndE_pos : 0 < S.bndE := by
  have := S.bndEps_pos
  have := S.L2_pos
  unfold bndE
  positivity

theorem bndE_nonneg : 0 ≤ S.bndE := S.bndE_pos.le

theorem bndR_pos : 0 < S.bndR := by
  have := S.bndEps_pos
  have := S.c.Cclip_pos
  unfold bndR
  positivity

/-- `E_b² = d₁/(2𝔏₂)`. -/
theorem bndE_sq : S.bndE ^ 2 = S.d1 / (2 * S.L2) := by
  have hL := S.L2_pos
  unfold bndE
  rw [div_pow, S.bndEps_sq, S.d2_eq]
  field_simp

/-- `E_b ≤ √d₁` (indeed `E_b² = d₁/(2𝔏₂) ≤ d₁`). -/
theorem bndE_le_sqrt_d1 : S.bndE ≤ Real.sqrt S.d1 := by
  have hL := S.L2_ge_one
  have hd := S.d1_pos
  apply Real.le_sqrt_of_sq_le
  rw [S.bndE_sq]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `E_b √d₁ ≤ d₁`. -/
theorem bndE_mul_sqrt_d1_le : S.bndE * Real.sqrt S.d1 ≤ S.d1 := by
  have hd := S.d1_pos
  have h1 := S.bndE_le_sqrt_d1
  have hs : 0 ≤ Real.sqrt S.d1 := Real.sqrt_nonneg _
  have hss : Real.sqrt S.d1 * Real.sqrt S.d1 = S.d1 := Real.mul_self_sqrt hd.le
  nlinarith

section Local
variable {S}

theorem fineCal : DirectFineResidualCalibration S.c S.X.cm S.X.Cm := S.cal.2.2.1

end Local

/-- The mean time constant `A = fineLocalMeanTimeConstant` is at most `𝔏₁`. -/
theorem locA_le : fineLocalMeanTimeConstant S.X.cm S.X.Cm ≤ S.L1 := by
  have h3 := S.fineCal.2.2.1
  have hA := Algorithm.Execution.fineLocalMeanTimeConstant_pos S.X.cm_pos S.X.Cm_ge
  have hC0 := S.c.one_le_C0
  have hCL := S.CL1_le_L1
  nlinarith

/-- The covariance constant `D = fineLocalCovConstant` is at most `𝔏₁`. -/
theorem locD_le : fineLocalCovConstant S.X.cm S.X.Cm ≤ S.L1 := by
  have h2 := S.fineCal.2.1
  have hD := Algorithm.Execution.fineLocalCovConstant_nonneg S.X.cm_pos S.X.Cm_ge
  have hC0 := S.c.one_le_C0
  have hCL := S.CL1_le_L1
  have h4 : (16 : ℝ) ≤ (S.c.C0 + 1) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  nlinarith

theorem fineSmallnessBase_le_four_radius :
    fineSmallnessBase S.X.cm S.X.Cm ≤ 4 * fineLocalRadius S.X.cm S.X.Cm := by
  unfold fineSmallnessBase
  exact min_le_left _ _

theorem fineSmallnessBase_le_inv_space :
    fineSmallnessBase S.X.cm S.X.Cm ≤ 1 / (864 * fineLocalMeanSpaceConstant S.X.cm S.X.Cm) := by
  unfold fineSmallnessBase
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem eight_le_base_mul_CL1 : 8 ≤ fineSmallnessBase S.X.cm S.X.Cm * S.c.CL1 := by
  have h1 := S.fineCal.1
  have hC0 := S.c.one_le_C0
  have h3 : (8 : ℝ) ≤ (S.c.C0 + 1) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  linarith

/-- The space constant `B = fineLocalMeanSpaceConstant` is at most `𝔏₁`. -/
theorem locB_le : fineLocalMeanSpaceConstant S.X.cm S.X.Cm ≤ S.L1 := by
  have hB : 0 < fineLocalMeanSpaceConstant S.X.cm S.X.Cm := by
    unfold fineLocalMeanSpaceConstant
    have : 0 < S.X.Cm := by linarith [S.X.Cm_ge]
    have := S.X.cm_pos
    positivity
  have hbase := fineSmallnessBase_pos S.X.cm_pos S.X.Cm_ge
  have h1 := S.fineSmallnessBase_le_inv_space
  have h8 := S.eight_le_base_mul_CL1
  have hCL := S.CL1_le_L1
  have hCL1 : 1 ≤ S.c.CL1 := S.c.one_le_CL1
  set B := fineLocalMeanSpaceConstant S.X.cm S.X.Cm with hBdef
  set base := fineSmallnessBase S.X.cm S.X.Cm with hbasedef
  have h2 : base * (864 * B) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  nlinarith [mul_pos hbase hB]

theorem two_le_CL1_mul_radius : 2 ≤ S.c.CL1 * fineLocalRadius S.X.cm S.X.Cm := by
  have h8 := S.eight_le_base_mul_CL1
  have h4 := S.fineSmallnessBase_le_four_radius
  have hCL1 : 1 ≤ S.c.CL1 := S.c.one_le_CL1
  nlinarith

/-- `h_f d₁ = 𝔏₂⁻⁵` is far below the local radius: `1000 h_f d₁ ≤ c₁`. -/
theorem thousand_hF_d1_le_radius : 1000 * (S.hF * S.d1) ≤ fineLocalRadius S.X.cm S.X.Cm := by
  have h1 := S.sched.retainedCal_hF_mul_d1
  have h2 := S.two_le_CL1_mul_radius
  have hbig := S.L2_ge_big
  have hCL := S.CL1_le_L1
  have hL12 := S.L1_le_L2
  have hCL1 : 1 ≤ S.c.CL1 := S.c.one_le_CL1
  have hL2 := S.L2_pos
  have hr : 0 < fineLocalRadius S.X.cm S.X.Cm := fineLocalRadius_pos S.X.cm_pos S.X.Cm_ge
  have hpow : 500 * S.L2 ≤ S.L2 ^ 5 := by
    have : (500 : ℝ) ≤ S.L2 ^ 4 := by
      have : (147460 : ℝ) ^ 4 ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by norm_num) hbig 4
      nlinarith [this, (by norm_num : (500 : ℝ) ≤ 147460 ^ 4)]
    calc 500 * S.L2 ≤ S.L2 ^ 4 * S.L2 := by nlinarith
      _ = S.L2 ^ 5 := by ring
  show 1000 * (S.sched.hF * S.sched.common.d1) ≤ _
  rw [h1]
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  have : 1000 ≤ fineLocalRadius S.X.cm S.X.Cm * S.L2 ^ 5 := by
    have h3 : 500 * S.c.CL1 ≤ S.L2 ^ 5 := by nlinarith
    have h4 : 2 * (500 * S.c.CL1) ≤ S.c.CL1 * fineLocalRadius S.X.cm S.X.Cm * (500 * S.c.CL1) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hr.le]
  linarith

/-- For every `0 < h ≤ h_f`: `1000 h d₁ ≤ c₁`. -/
theorem thousand_h_d1_le_radius {h : ℝ} (_hh : 0 < h) (hf : h ≤ S.hF) :
    1000 * (h * S.d1) ≤ fineLocalRadius S.X.cm S.X.Cm := by
  have h1 := S.thousand_hF_d1_le_radius
  have hd := S.d1_pos
  have : h * S.d1 ≤ S.hF * S.d1 := mul_le_mul_of_nonneg_right hf hd.le
  linarith

/-- `h d₁ ≤ 𝔏₂⁻⁵` for `h ≤ h_f`. -/
theorem h_mul_d1_le {h : ℝ} (hf : h ≤ S.hF) : h * S.d1 ≤ 1 / S.L2 ^ 5 := by
  have h1 := S.sched.retainedCal_hF_mul_d1
  have hd := S.d1_pos
  have : h * S.d1 ≤ S.hF * S.d1 := mul_le_mul_of_nonneg_right hf hd.le
  exact this.trans (le_of_eq h1)

/-- `h ≤ 𝔏₂⁻⁵` for `0 < h ≤ h_f` (as `d₁ ≥ 1`). -/
theorem h_le_inv_L2_pow {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) : h ≤ 1 / S.L2 ^ 5 := by
  have h1 := S.h_mul_d1_le hf
  have hd : 1 ≤ S.d1 := S.sched.common.one_lt_d1.le
  nlinarith

/-- `3 h ≤ 1` for `0 < h ≤ h_f`. -/
theorem three_h_le_one {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) : 3 * h ≤ 1 := by
  have h1 := S.h_le_inv_L2_pow hh hf
  have hbig := S.L2_ge_big
  have h5 : (3 : ℝ) ≤ S.L2 ^ 5 := by
    have : (1 : ℝ) ≤ S.L2 ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [S.L2_pos]
  have : 1 / S.L2 ^ 5 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h5
  linarith

/-- `3 B h d₁ ≤ 1` for `h ≤ h_f` (closes the spatial part of the residual). -/
theorem three_B_h_d1_le_one {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) :
    3 * fineLocalMeanSpaceConstant S.X.cm S.X.Cm * (h * S.d1) ≤ 1 := by
  have h1 := S.h_mul_d1_le hf
  have hB := S.locB_le
  have hL12 := S.L1_le_L2
  have hbig := S.L2_ge_big
  have hL2 := S.L2_pos
  have hB0 : 0 ≤ fineLocalMeanSpaceConstant S.X.cm S.X.Cm := by
    unfold fineLocalMeanSpaceConstant
    have : 0 < S.X.Cm := by linarith [S.X.Cm_ge]
    have := S.X.cm_pos
    positivity
  have hhd : 0 ≤ h * S.d1 := by have := S.d1_pos; positivity
  have h5 : 3 * S.L2 ≤ S.L2 ^ 5 := by
    have : (3 : ℝ) ≤ S.L2 ^ 4 := by
      have : (1 : ℝ) ≤ S.L2 := by linarith
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 147460) hbig 4, (by norm_num : (3:ℝ) ≤ 147460 ^ 4)]
    calc 3 * S.L2 ≤ S.L2 ^ 4 * S.L2 := by nlinarith
      _ = S.L2 ^ 5 := by ring
  have hx : 3 * fineLocalMeanSpaceConstant S.X.cm S.X.Cm * (h * S.d1) ≤ 3 * S.L2 * (1 / S.L2 ^ 5) := by
    have := mul_le_mul (by linarith : 3 * fineLocalMeanSpaceConstant S.X.cm S.X.Cm ≤ 3 * S.L2) h1 hhd
      (by positivity)
    exact this
  have : 3 * S.L2 * (1 / S.L2 ^ 5) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact h5
  linarith

end DirApproxSchedData

end SqrtDiffusion.Parameters
