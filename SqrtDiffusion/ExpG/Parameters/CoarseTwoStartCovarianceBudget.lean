import SqrtDiffusion.Parameters.CoarseTwoStartCovarianceBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # The unchanged source scale pays the absolute-only covariance cutoff
Arithmetic adapted with attribution from the independently compiled
coarse-two-start-covariance-statement-independent-20261015/ScalarFeasibility.lean,
SHA256 7747510a043df9019fe4f2fef6b848ddbaddb7498f274141ccc7ba5262892dab. -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
open SqrtDiffusion.Parameters SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {ϑ : ℝ}
variable {J : ℕ} {b d1 h L Cstar : ℝ}

theorem two_start_covariance_logarithm_bound (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar) :
    Real.log (80*b^2/ϑ) ≤ 2562*b := by
  have hb := p.b_pos
  have hθ := p.theta_pos
  have hb8 := p.b_large
  have hlo : 1/1000000 ≤ ϑ := by have := p.theta_lo; unfold thetaLo at this; linarith
  have harg : 80*b^2/ϑ ≤ 80000000*b^2 := by
    rw [div_le_iff₀ hθ]
    have : 0 ≤ b^2 := by positivity
    nlinarith
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 80*b^2/ϑ) harg
  rw [Real.log_mul (by norm_num : (80000000:ℝ)≠0) (pow_ne_zero 2 hb.ne'), Real.log_pow] at hl
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<80000000)
  have hlogb := Real.log_le_sub_one_of_pos hb
  push_cast at hl
  nlinarith

theorem two_start_covariance_source_guard (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar) :
    64*(34*h^2)*(coarseTwoStartOffsetBudget J d1 + Real.log (80*b^2/ϑ)) ≤ (ϑ/5) := by
  have hb := p.b_pos
  have hj := p.J_cube
  have hb45 : b^4 ≤ b^5 := pow_le_pow_right₀ p.large.le (by decide)
  have hD : h^2*coarseTwoStartOffsetBudget J d1 ≤ 2048*(J:ℝ)^3/b^4 := by
    calc _ = (2048*(J:ℝ)^3)*(h^2*d1) := by unfold coarseTwoStartOffsetBudget; ring
         _ ≤ (2048*(J:ℝ)^3)*(1/b^5) :=
           mul_le_mul_of_nonneg_left p.step_square (by positivity)
         _ = (2048*(J:ℝ)^3)/b^5 := by ring
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hb 4) hb45
  have hl : h^2*Real.log (80*b^2/ϑ) ≤ 2562/b^4 := by
    calc _ ≤ h^2*(2562*b) := mul_le_mul_of_nonneg_left p.two_start_covariance_logarithm_bound (sq_nonneg h)
         _ ≤ (1/b^5)*(2562*b) := mul_le_mul_of_nonneg_right p.step_square_plain (by positivity)
         _ = _ := by field_simp
  have hs : h^2*(coarseTwoStartOffsetBudget J d1 + Real.log (80*b^2/ϑ)) ≤
      2369*(J:ℝ)^3/b^4 := by
    calc _ ≤ 2048*(J:ℝ)^3/b^4 + 2562/b^4 := by nlinarith
         _ = (2048*(J:ℝ)^3+2562)/b^4 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (pow_nonneg hb.le 4)
  have hb8 := p.b_large
  have hJb := p.J_cube_le_b
  have hlo : 2/10000000 ≤ ϑ/5 := by have := p.theta_lo; unfold thetaLo at this; linarith
  have hb4 : (800000000:ℝ)^3*b ≤ b^4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 800000000) hb8 3
    calc _ ≤ b^3*b := mul_le_mul_of_nonneg_right this hb.le
         _ = _ := by ring
  have hlast : 64*34*(2369*(J:ℝ)^3/b^4) ≤ (ϑ/5) := by
    rw [show 64*34*(2369*(J:ℝ)^3/b^4) = (64*34*2369*(J:ℝ)^3)/b^4 by ring]
    apply (div_le_iff₀ (pow_pos hb 4)).mpr
    have hb4p : 0 < b^4 := pow_pos hb 4
    have := mul_le_mul_of_nonneg_right hlo hb4p.le
    norm_num at hb4 this ⊢
    nlinarith
  have hf := (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 64*34)).trans hlast
  nlinarith

/-- The literal offset modulus inherits the paid logarithmic guard. -/
theorem two_start_covariance_norm_guard (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
    {c : ℂ} (hc : ‖c‖≤34*h^2) :
    64*‖c‖*(coarseTwoStartOffsetBudget J d1 + Real.log (80*b^2/ϑ))≤(ϑ/5) := by
  have hθ := p.theta_pos
  have hle := p.theta_hi
  have harg : 1≤80*b^2/ϑ := by
    rw [le_div_iff₀ hθ]
    have := one_le_pow₀ p.large.le (n := 2)
    nlinarith
  have hlog : 0≤Real.log (80*b^2/ϑ) := Real.log_nonneg harg
  have hD : 0≤coarseTwoStartOffsetBudget J d1 := by linarith [p.two_start_offset_budget_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num))
    (add_nonneg hD hlog)).trans p.two_start_covariance_source_guard

/-- The floor used in the covariance proof has exactly the displayed logarithm. -/
theorem two_start_covariance_log_identity (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar) :
    (8:ℝ)*2/(((ϑ/5))*(1/b^2))=80*b^2/ϑ := by
  have hb := p.b_pos.ne'
  have hθ := p.theta_pos.ne'
  field_simp
  norm_num

end SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
