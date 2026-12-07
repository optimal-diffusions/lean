import SqrtDiffusion.Parameters.CoarseSignedTraceBudget
import SqrtDiffusion.Parameters.CoarseInjectivityMargins

/-! # The original source margins pay the four actual quadratic density remainders

Each term fits 1/16 before the original density constant 4 is applied. No
calibration or prior-moment premise is hidden in these scalar inequalities.
-/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open Posterior Predictor
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The effective start trace fits the original squared-step intrinsic budget. -/
theorem densityRemainder_start_trace_budget :
    h^2*(80*coarseTrajectoryDbar J b d1 h L Cstar)≤1/16 := by
  have hb := p.b_pos
  have hj0 : (0:ℝ)≤J := Nat.cast_nonneg _
  have hK : (512000:ℝ)≤b^4 := (show (512000:ℝ)≤100000000 by norm_num).trans
    (p.frobenius_b_large.trans (le_self_pow₀ p.large.le (by decide : (4:ℕ)≠0)))
  calc
    _ ≤ h^2*(80*(400*(J:ℝ)^3*d1)) := by gcongr; exact p.Dbar_le
    _ = (32000*(J:ℝ)^3)*(h^2*d1) := by ring
    _ ≤ (32000*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
    _ ≤ (32000*b)*(1/b^5) := by gcongr; exact p.J_cube_le_b
    _ = 32000/b^4 := by field_simp
    _ ≤ 1/16 := (div_le_iff₀ (pow_pos hb 4)).2 (by linarith)

/-- All four coefficients are paid together with the original density constant 4. -/
theorem densityRemainder_budget (hC : 1≤Cstar) :
    4*h^2*(80*coarseTrajectoryDbar J b d1 h L Cstar+(7584*L)^2+
      (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2+
      ((10/3)*lebesgueLog (J-1)*(7584*L))^2)≤1 := by
  have htrace := p.densityRemainder_start_trace_budget
  have hM0 : 0≤h*(7584*L) := by have := p.step_pos; have := p.tolerance_pos; positivity
  have hM := p.frobenius_h_covariance_le_kappa.trans p.frobenius_kappa_le_sixteenth
  have hc : h^2*(7584*L)^2≤1/16 := by nlinarith [sq_nonneg (h*(7584*L)-1/16)]
  have hf := p.injectivity_causal_budget hC
  have hfh := mul_le_mul_of_nonneg_right hf p.step_pos.le
  have hv : h^2*(lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2≤1/16 := by
    nlinarith [p.frobenius_step_le_half]
  have hk := p.frobenius_kappa_le_sixteenth
  have hk0 : 0≤lebesgueLog (J-1)*h*(7584*L) := by
    have := p.step_pos; have := p.tolerance_pos; have := lebesgueLog_nonneg (J-1); positivity
  have hj : h^2*((10/3)*lebesgueLog (J-1)*(7584*L))^2≤1/16 := by
    have hsq : (lebesgueLog (J-1)*h*(7584*L))^2≤(1/16)^2 :=
      pow_le_pow_left₀ hk0 hk 2
    nlinarith
  nlinarith

/-- Causal time is retained before using the whole-step quadratic margin. -/
theorem densityRemainder_time_budget (hC : 1≤Cstar) {τ : ℝ} (hτ : 0≤τ) (hτh : τ≤h) :
    4*τ^2*(80*coarseTrajectoryDbar J b d1 h L Cstar+(7584*L)^2+
      (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2+
      ((10/3)*lebesgueLog (J-1)*(7584*L))^2)≤1 := by
  refine le_trans ?_ (p.densityRemainder_budget hC)
  have hsum : 0≤80*coarseTrajectoryDbar J b d1 h L Cstar+(7584*L)^2+
      (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2+
      ((10/3)*lebesgueLog (J-1)*(7584*L))^2 := by have := p.Dbar_nonneg; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hτh 2) (by norm_num)) hsum

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
