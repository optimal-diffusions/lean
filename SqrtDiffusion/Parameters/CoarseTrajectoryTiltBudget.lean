import SqrtDiffusion.Parameters.CoarseTrajectoryDisplacementBudget

/-! # Discharged logarithmic and epsilon guards for the genuine hull continuation -/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open SqrtDiffusion.Posterior
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem Dbar_nonneg : 0 ≤ coarseTrajectoryDbar J b d1 h L Cstar := by
  have hd := p.intrinsic
  have hL := p.tolerance_pos
  have hQ := p.Q_pos
  unfold coarseTrajectoryDbar positiveTrajectoryBudget
  positivity

theorem log_guard_le : Real.log (16/((1/80)*min 1 (12*L))) ≤ 1282*b := by
  have hb := p.b_pos
  have hL := p.tolerance_pos
  have hmin : 1/b^2 ≤ min 1 (12*L) := by
    apply le_min
    · exact (div_le_one (pow_pos hb 2)).mpr (one_le_pow₀ p.large.le)
    · exact p.tolerance_lower.trans (by linarith)
  have hm : 0 < min 1 (12*L) := lt_min (by norm_num) (by positivity)
  have harg : 16/((1/80)*min 1 (12*L)) ≤ 1280*b^2 := by
    calc _ = 1280/min 1 (12*L) := by ring
         _ ≤ 1280/(1/b^2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hmin
         _ = _ := by field_simp
  have hl := Real.log_le_log (by positivity : (0:ℝ)<16/((1/80)*min 1 (12*L))) harg
  rw [Real.log_mul (by norm_num : (1280:ℝ)≠0) (pow_ne_zero 2 hb.ne'), Real.log_pow] at hl
  have h1280 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1280)
  have hlogb := Real.log_le_sub_one_of_pos hb
  have hb1 := p.large.le
  nlinarith

/-- The exact fixed E bounds epsilon without changing the posterior exponent. -/
theorem epsilon_le : 34*h^2*coarseTrajectoryDbar J b d1 h L Cstar/(1/80) ≤
    coarseTrajectoryE*(J:ℝ)^3/b^5 := by
  have hb := p.b_pos
  have hD := mul_le_mul_of_nonneg_left p.Dbar_le (by positivity : (0:ℝ)≤34*h^2/(1/80))
  have hs := mul_le_mul_of_nonneg_left p.step_square (by positivity : (0:ℝ)≤1088000*(J:ℝ)^3)
  calc _ ≤ 1088000*(J:ℝ)^3*(h^2*d1) := by nlinarith [hD]
       _ ≤ 1088000*(J:ℝ)^3*(1/b^5) := hs
       _ ≤ coarseTrajectoryE*(J:ℝ)^3/b^5 := by
         unfold coarseTrajectoryE
         calc _ = 1088000*((J:ℝ)^3/b^5) := by ring
              _ ≤ 1100000*((J:ℝ)^3/b^5) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = _ := by ring

/-- The source logarithmic tilt guard is proved from the constants-only 100000000 margin. -/
theorem tilt_guard : 64*(34*h^2)*(coarseTrajectoryDbar J b d1 h L Cstar +
    Real.log (16/((1/80)*min 1 (12*L)))) ≤ 1/80 := by
  have hb := p.b_pos
  have hj := p.J_cube
  have hb45 : b^4 ≤ b^5 := pow_le_pow_right₀ p.large.le (by decide)
  have hD : h^2*coarseTrajectoryDbar J b d1 h L Cstar ≤ 400*(J:ℝ)^3/b^4 := by
    calc _ ≤ h^2*(400*(J:ℝ)^3*d1) := mul_le_mul_of_nonneg_left p.Dbar_le (sq_nonneg h)
         _ = (400*(J:ℝ)^3)*(h^2*d1) := by ring
         _ ≤ (400*(J:ℝ)^3)*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
         _ = (400*(J:ℝ)^3)/b^5 := by ring
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hb 4) hb45
  have hlog : h^2*Real.log (16/((1/80)*min 1 (12*L))) ≤ 1282/b^4 := by
    calc _ ≤ h^2*(1282*b) := mul_le_mul_of_nonneg_left p.log_guard_le (sq_nonneg h)
         _ ≤ (1/b^5)*(1282*b) := mul_le_mul_of_nonneg_right p.step_square_plain (by positivity)
         _ = _ := by field_simp
  have hsum : h^2*(coarseTrajectoryDbar J b d1 h L Cstar +
      Real.log (16/((1/80)*min 1 (12*L)))) ≤ 561*(J:ℝ)^3/b^4 := by
    calc _ ≤ 400*(J:ℝ)^3/b^4 + 1282/b^4 := by nlinarith
         _ = (400*(J:ℝ)^3+1282)/b^4 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (pow_nonneg hb.le 4)
  have hbig := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.2.2.1
  have hp : b ≤ b^4 := le_self_pow₀ p.large.le (by decide : (4:ℕ)≠0)
  have hlast : 64*34*(561*(J:ℝ)^3/b^4) ≤ 1/80 := by
    calc _ = (64*34*561*(J:ℝ)^3)/b^4 := by ring
         _ ≤ 1/80 := (div_le_iff₀ (pow_pos hb 4)).mpr (by nlinarith)
  have hfinal := (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤64*34)).trans hlast
  nlinarith

/-- The original E margin also discharges the full epsilon-square contribution. -/
theorem epsilon_sq_guard :
    3584*(34*h^2*coarseTrajectoryDbar J b d1 h L Cstar/(1/80))^2 ≤
      32*interpolationRemainderConstant 2*coarseTrajectoryQ J b := by
  have hb := p.b_pos
  have he0 : 0 ≤ 34*h^2*coarseTrajectoryDbar J b d1 h L Cstar/(1/80) := by
    have := p.Dbar_nonneg; positivity
  have he := pow_le_pow_left₀ he0 p.epsilon_le 2
  have hE := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.2.1
  have hC := one_le_interpolationRemainderConstant_two
  have hp : b ≤ b^9 := le_self_pow₀ p.large.le (by decide : (9:ℕ)≠0)
  have hCpow : b^9 ≤ interpolationRemainderConstant 2*b^9 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (pow_nonneg hb.le 9)
  have hmargin : 7*coarseTrajectoryE^2*(J:ℝ)^3 ≤ interpolationRemainderConstant 2*b^9 :=
    hE.trans (hp.trans hCpow)
  calc _ ≤ 3584*(coarseTrajectoryE*(J:ℝ)^3/b^5)^2 :=
          mul_le_mul_of_nonneg_left he (by norm_num)
       _ = (7*coarseTrajectoryE^2*(J:ℝ)^3)*(512*(J:ℝ)^3/b^10) := by ring
       _ ≤ (interpolationRemainderConstant 2*b^9)*(512*(J:ℝ)^3/b^10) :=
          mul_le_mul_of_nonneg_right hmargin (by positivity)
       _ = _ := by unfold coarseTrajectoryQ; field_simp; ring
end SqrtDiffusion.Parameters.CoarseTrajectoryScale
