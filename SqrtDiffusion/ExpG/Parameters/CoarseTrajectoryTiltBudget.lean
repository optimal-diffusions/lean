import SqrtDiffusion.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Discharged logarithmic and epsilon guards for the genuine hull continuation -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
open SqrtDiffusion.Parameters SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {θ : ℝ}
open SqrtDiffusion.Posterior
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale θ J b d1 h L Cstar)
include p

/-- A large lower bound for `b` from the fixed calibration (`10⁸ J³ ≤ b`, `J ≥ 2`). -/
theorem b_large : 800000000 ≤ b := by
  have hbig := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.2.2.1
  have hj := p.J_cube
  nlinarith

/-- The exponent `θ' = 2θ/5` is at least `4 · 10⁻⁷`. -/
theorem theta'_ge : 4 / 10000000 ≤ 2 * θ / 5 := by
  have := p.theta_lo
  unfold thetaLo at this
  linarith

theorem log_guard_le : Real.log (16/((2*θ/5)*min 1 (12*L))) ≤ 1282*b := by
  have hb := p.b_pos
  have hL := p.tolerance_pos
  have hθ := p.theta_pos
  have hb8 := p.b_large
  have ht := p.theta'_ge
  have hmin : 1/b^2 ≤ min 1 (12*L) := by
    apply le_min
    · exact (div_le_one (pow_pos hb 2)).mpr (one_le_pow₀ p.large.le)
    · exact p.tolerance_lower.trans (by linarith)
  have hm : 0 < min 1 (12*L) := lt_min (by norm_num) (by positivity)
  have ht0 : 0 < 2*θ/5 := lt_of_lt_of_le (by norm_num) ht
  have hprod : (4/10000000:ℝ)*(1/b^2) ≤ (2*θ/5)*min 1 (12*L) :=
    mul_le_mul ht hmin (by positivity) ht0.le
  have harg : 16/((2*θ/5)*min 1 (12*L)) ≤ 40000000*b^2 := by
    calc _ ≤ 16/((4/10000000:ℝ)*(1/b^2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod
      _ = _ := by field_simp; ring
  have hl := Real.log_le_log (by positivity : (0:ℝ)<16/((2*θ/5)*min 1 (12*L))) harg
  rw [Real.log_mul (by norm_num : (40000000:ℝ)≠0) (pow_ne_zero 2 hb.ne'), Real.log_pow] at hl
  have h1280 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<40000000)
  have hlogb := Real.log_le_sub_one_of_pos hb
  have hb1 := p.large.le
  push_cast at hl
  nlinarith

/-- The exact fixed E bounds epsilon without changing the posterior exponent. -/
theorem epsilon_le : 34*h^2*coarseTrajectoryDbar J b d1 h L Cstar/(2*θ/5) ≤
    34000000000*(J:ℝ)^3/b^5 := by
  have hb := p.b_pos
  have hθ := p.theta_pos
  have ht := p.theta'_ge
  have ht0 : 0 < 2*θ/5 := lt_of_lt_of_le (by norm_num) ht
  have hinv : 1/(2*θ/5) ≤ 2500000 := by
    rw [div_le_iff₀ ht0]; linarith
  calc _ = (34*h^2*(1/(2*θ/5)))*coarseTrajectoryDbar J b d1 h L Cstar := by ring
       _ ≤ (34*h^2*2500000)*coarseTrajectoryDbar J b d1 h L Cstar := by
         apply mul_le_mul_of_nonneg_right _ p.Dbar_nonneg
         exact mul_le_mul_of_nonneg_left hinv (by positivity)
       _ ≤ (34*h^2*2500000)*(400*(J:ℝ)^3*d1) :=
         mul_le_mul_of_nonneg_left p.Dbar_le (by positivity)
       _ = 34*400*2500000*(J:ℝ)^3*(h^2*d1) := by ring
       _ ≤ 34*400*2500000*(J:ℝ)^3*(1/b^5) :=
         mul_le_mul_of_nonneg_left p.step_square (by positivity)
       _ = _ := by ring

/-- The source logarithmic tilt guard at the exponent `θ'`. -/
theorem tilt_guard : 64*(34*h^2)*(coarseTrajectoryDbar J b d1 h L Cstar +
    Real.log (16/((2*θ/5)*min 1 (12*L)))) ≤ 2*θ/5 := by
  have hb := p.b_pos
  have hj := p.J_cube
  have hb8 := p.b_large
  have ht := p.theta'_ge
  have hb45 : b^4 ≤ b^5 := pow_le_pow_right₀ p.large.le (by decide)
  have hD : h^2*coarseTrajectoryDbar J b d1 h L Cstar ≤ 400*(J:ℝ)^3/b^4 := by
    calc _ ≤ h^2*(400*(J:ℝ)^3*d1) := mul_le_mul_of_nonneg_left p.Dbar_le (sq_nonneg h)
         _ = (400*(J:ℝ)^3)*(h^2*d1) := by ring
         _ ≤ (400*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
         _ = (400*(J:ℝ)^3)/b^5 := by ring
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hb 4) hb45
  have hlog : h^2*Real.log (16/((2*θ/5)*min 1 (12*L))) ≤ 1282/b^4 := by
    calc _ ≤ h^2*(1282*b) := mul_le_mul_of_nonneg_left p.log_guard_le (sq_nonneg h)
         _ ≤ (1/b^5)*(1282*b) := mul_le_mul_of_nonneg_right p.step_square_plain (by positivity)
         _ = _ := by field_simp
  have hsum : h^2*(coarseTrajectoryDbar J b d1 h L Cstar +
      Real.log (16/((2*θ/5)*min 1 (12*L)))) ≤ 561*(J:ℝ)^3/b^4 := by
    calc _ ≤ 400*(J:ℝ)^3/b^4 + 1282/b^4 := by nlinarith
         _ = (400*(J:ℝ)^3+1282)/b^4 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (pow_nonneg hb.le 4)
  have hJb := p.J_cube_le_b
  have hb4 : 800000000^3*b ≤ b^4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 800000000) hb8 3
    calc _ ≤ b^3*b := mul_le_mul_of_nonneg_right this hb.le
         _ = _ := by ring
  have hlast : 64*34*(561*(J:ℝ)^3/b^4) ≤ 4/10000000 := by
    calc _ = (64*34*561*(J:ℝ)^3)/b^4 := by ring
         _ ≤ 4/10000000 := (div_le_iff₀ (pow_pos hb 4)).mpr (by norm_num at hb4 ⊢; linarith)
  have hfinal := (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤64*34)).trans hlast
  nlinarith

/-- The original E margin also discharges the full epsilon-square contribution. -/
theorem epsilon_sq_guard :
    3584*(34*h^2*coarseTrajectoryDbar J b d1 h L Cstar/(2*θ/5))^2 ≤
      32*interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
  have hb := p.b_pos
  have hb8 := p.b_large
  have hJb := p.J_cube_le_b
  have hθ := p.theta_pos
  have ht := p.theta'_ge
  have ht0 : 0 < 2*θ/5 := lt_of_lt_of_le (by norm_num) ht
  have he0 : 0 ≤ 34*h^2*coarseTrajectoryDbar J b d1 h L Cstar/(2*θ/5) := by
    have := p.Dbar_nonneg; positivity
  have he := pow_le_pow_left₀ he0 p.epsilon_le 2
  have hC := one_le_interpolationRemainderConstant_two
  have hp9 : (800000000:ℝ)^8*b ≤ b^9 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 800000000) hb8 8
    calc _ ≤ b^8*b := mul_le_mul_of_nonneg_right this hb.le
         _ = _ := by ring
  have hCpow : b^9 ≤ interpolationRemainderConstant 2*b^9 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (pow_nonneg hb.le 9)
  have hJ3 : 0 ≤ (J:ℝ)^3 := by positivity
  have hmargin : 2*34000000000^2*(J:ℝ)^3*4*448 ≤ interpolationRemainderConstant 2*b^9 := by
    have : 2*34000000000^2*(J:ℝ)^3*4*448 ≤ (800000000:ℝ)^8*b := by
      norm_num
      nlinarith
    exact this.trans (hp9.trans hCpow)
  calc _ ≤ 3584*(34000000000*(J:ℝ)^3/b^5)^2 :=
          mul_le_mul_of_nonneg_left he (by norm_num)
       _ = (3584*34000000000^2*(J:ℝ)^3)*((J:ℝ)^3/b^10) := by ring
       _ ≤ (interpolationRemainderConstant 2*b^9)*(512*(J:ℝ)^3/b^10) := by
         have h1 : 3584*34000000000^2*(J:ℝ)^3 ≤ (interpolationRemainderConstant 2*b^9)*512 := by
           nlinarith
         calc _ = (3584*34000000000^2*(J:ℝ)^3)*((J:ℝ)^3/b^10) := by ring
           _ ≤ ((interpolationRemainderConstant 2*b^9)*512)*((J:ℝ)^3/b^10) :=
             mul_le_mul_of_nonneg_right h1 (by positivity)
           _ = _ := by ring
       _ = _ := by unfold coarseTrajectoryQ; field_simp; ring
end SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale
