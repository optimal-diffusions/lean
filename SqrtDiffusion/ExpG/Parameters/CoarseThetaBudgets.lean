import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.Parameters.CoarseAuxiliaryDensityBudget
import SqrtDiffusion.Parameters.CoarseDensityRemainderBudget

/-! # Scalar budgets whose constants carry the factor `1/θ`

The moment bounds along the hull curve are `(1/θ')`-multiples of `Dbar` (`80 Dbar` at `θ = 1/32`).  The budgets
below are the versions of `Parameters.CoarseTrajectoryScale.*` with `80` replaced by `5/(2θ)` (so that
`θ ≥ 10⁻⁶` gives `5/(2θ) ≤ 2500000`); each is paid by the schedule exactly as before (`h² d₁ ≤ b⁻⁵`, `J³ ≤ b`,
`b ≥ 10⁸`), with a margin of more than `10²⁰`. -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
open SqrtDiffusion.Parameters SqrtDiffusion.Parameters.CoarseTrajectoryScale
open SqrtDiffusion.Posterior Predictor
variable {ϑ : ℝ}
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
include p

/-- `5/(2ϑ) ≤ 2500000`. -/
theorem inv_theta_le : 5 / (2 * ϑ) ≤ 2500000 := by
  have hθ := p.theta_pos
  have hlo : 1 / 1000000 ≤ ϑ := by have := p.theta_lo; unfold thetaLo at this; linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem inv_theta_pos : 0 < 5 / (2 * ϑ) := by have := p.theta_pos; positivity

/-- `b^4` is huge. -/
theorem b4_large : (100000000000000000000000000000000 : ℝ) ≤ b ^ 4 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100000000) p.frobenius_b_large 4
  norm_num at h ⊢
  linarith

theorem auxiliaryDensity_start_trace_budget :
    (3*h)^2*(5/(2*ϑ)*coarseTrajectoryDbar J b d1 h L Cstar)≤1/16 := by
  have hb := p.b_pos
  have hK := p.b4_large
  have hk := p.inv_theta_le
  have hD := p.Dbar_nonneg
  calc
    _ ≤ (3*h)^2*(2500000*coarseTrajectoryDbar J b d1 h L Cstar) := by
        gcongr
    _ ≤ (3*h)^2*(2500000*(400*(J:ℝ)^3*d1)) := by gcongr; exact p.Dbar_le
    _ = (9000000000*(J:ℝ)^3)*(h^2*d1) := by ring
    _ ≤ (9000000000*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
    _ ≤ (9000000000*b)*(1/b^5) := by gcongr; exact p.J_cube_le_b
    _ = 9000000000/b^4 := by field_simp
    _ ≤ 1/16 := (div_le_iff₀ (pow_pos hb 4)).2 (by nlinarith [p.b4_large])

theorem densityRemainder_start_trace_budget :
    h^2*(5/(2*ϑ)*coarseTrajectoryDbar J b d1 h L Cstar)≤1/16 := by
  have hb := p.b_pos
  have hK := p.b4_large
  have hk := p.inv_theta_le
  have hD := p.Dbar_nonneg
  calc
    _ ≤ h^2*(2500000*coarseTrajectoryDbar J b d1 h L Cstar) := by
        gcongr
    _ ≤ h^2*(2500000*(400*(J:ℝ)^3*d1)) := by gcongr; exact p.Dbar_le
    _ = (1000000000*(J:ℝ)^3)*(h^2*d1) := by ring
    _ ≤ (1000000000*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
    _ ≤ (1000000000*b)*(1/b^5) := by gcongr; exact p.J_cube_le_b
    _ = 1000000000/b^4 := by field_simp
    _ ≤ 1/16 := (div_le_iff₀ (pow_pos hb 4)).2 (by nlinarith [p.b4_large])

theorem densityRemainder_budget (hC : 1≤Cstar) :
    4*h^2*(5/(2*ϑ)*coarseTrajectoryDbar J b d1 h L Cstar+(7584*L)^2+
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

theorem densityRemainder_time_budget (hC : 1≤Cstar) {τ : ℝ} (hτ : 0≤τ) (hτh : τ≤h) :
    4*τ^2*(5/(2*ϑ)*coarseTrajectoryDbar J b d1 h L Cstar+(7584*L)^2+
      (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2+
      ((10/3)*lebesgueLog (J-1)*(7584*L))^2)≤1 := by
  refine le_trans ?_ (p.densityRemainder_budget hC)
  have hsum : 0≤5/(2*ϑ)*coarseTrajectoryDbar J b d1 h L Cstar+(7584*L)^2+
      (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2+
      ((10/3)*lebesgueLog (J-1)*(7584*L))^2 := by
    have := p.Dbar_nonneg; have := p.inv_theta_pos; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hτh 2) (by norm_num)) hsum

theorem signedTrace_scalar_covariance_budget :
    70/ϑ*h*coarseTrajectoryDbar J b d1 h L Cstar ≤
      interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  have hb := p.b_pos
  have hθ := p.theta_pos
  have hlo : 1 / 1000000 ≤ ϑ := by have := p.theta_lo; unfold thetaLo at this; linarith
  have hinv : 70/ϑ ≤ 70000000 := by rw [div_le_iff₀ hθ]; linarith
  have hK := p.b4_large
  have hfrac : 28000000000/b^4≤1 := (div_le_one (pow_pos hb 4)).2 (by linarith)
  apply (le_div_iff₀ p.step_pos).2
  calc
    _ = (70/ϑ)*h^2*coarseTrajectoryDbar J b d1 h L Cstar := by ring
    _ ≤ 70000000*h^2*coarseTrajectoryDbar J b d1 h L Cstar := by
        have := p.Dbar_nonneg
        gcongr
    _ ≤ 70000000*h^2*(400*(J:ℝ)^3*d1) :=
      mul_le_mul_of_nonneg_left p.Dbar_le (by positivity)
    _ = (28000000000*(J:ℝ)^3)*(h^2*d1) := by ring
    _ ≤ (28000000000*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
    _ = coarseTrajectoryQ J b*(1750000000/b^4) := by unfold coarseTrajectoryQ; field_simp; ring
    _ ≤ coarseTrajectoryQ J b*1 := by
        apply mul_le_mul_of_nonneg_left _ p.Q_pos.le
        rw [div_le_one (pow_pos hb 4)]; nlinarith
    _ ≤ interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
      have he := mul_le_mul_of_nonneg_right one_le_interpolationRemainderConstant_two p.Q_pos.le
      simpa only [mul_one,one_mul] using he

end SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
