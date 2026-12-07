import SqrtDiffusion.Parameters.CoarseTrajectoryScalarBase

/-! # The source displacement budget closes both covariance and KL smallness -/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open SqrtDiffusion.Posterior
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem delta_sq_le : (coarseTrajectoryDelta J b h L Cstar)^2 ≤ coarseTrajectoryQ J b*(12*L) := by
  have hb := p.b_pos
  have hL := p.tolerance_pos
  have hK := p.scaled_J_power (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.1 2
  have hpow : b^3 ≤ b^5 := pow_le_pow_right₀ p.large.le (by decide)
  have hfac : coarseTrajectoryA^2*Cstar^2*(J:ℝ)^5*h^2 ≤ 1 := by
    have hh := (le_div_iff₀ (pow_pos hb 5)).mp p.step_square_plain
    calc _ ≤ b^5*h^2 := mul_le_mul_of_nonneg_right (hK.trans hpow) (sq_nonneg h)
         _ ≤ 1 := by nlinarith
  have hs := Real.sq_sqrt (div_nonneg hL.le hb.le)
  have hbase : 0 ≤ (J:ℝ)^3*L/b := by positivity
  have he : (coarseTrajectoryDelta J b h L Cstar)^2 =
      (coarseTrajectoryA^2*Cstar^2*(J:ℝ)^5*h^2)*((J:ℝ)^3*L/b) := by
    unfold coarseTrajectoryDelta
    rw [mul_pow, hs]
    ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_right hfac hbase
  calc _ ≤ 1*((J:ℝ)^3*L/b) := hm
       _ ≤ 192*((J:ℝ)^3*L/b) := by nlinarith
       _ = coarseTrajectoryQ J b*(12*L) := by unfold coarseTrajectoryQ; ring

/-- The exact displacement also gives the small three-point KL correction. -/
theorem delta_kl_margin : 3*Real.sqrt 3*coarseTrajectoryDelta J b h L Cstar*Real.sqrt L ≤ 1/b := by
  have hb := p.b_pos
  have hL := p.tolerance_pos
  have hC := p.auxiliary_nonneg
  have ha := coarseTrajectoryA_pos
  have hh := p.step_pos
  have hK := p.scaled_J_power (coarseTrajectoryB_terms hC).2.1 1
  have hp : b^2 ≤ b^3 := pow_le_pow_right₀ p.large.le (by decide)
  have hcoef : (3*Real.sqrt 3*coarseTrajectoryA*Cstar)*(J:ℝ)^4 ≤ b^3 := hK.trans hp
  have hroot : Real.sqrt (L/b) ≤ Real.sqrt L := Real.sqrt_le_sqrt (by
    apply (div_le_iff₀ hb).mpr
    nlinarith [mul_le_mul_of_nonneg_left p.large.le hL.le])
  have hs := Real.sq_sqrt hL.le
  calc _ ≤ 3*Real.sqrt 3*(coarseTrajectoryA*Cstar*(J:ℝ)^4*h*Real.sqrt L)*Real.sqrt L := by
         unfold coarseTrajectoryDelta
         gcongr
       _ = ((3*Real.sqrt 3*coarseTrajectoryA*Cstar)*(J:ℝ)^4)*h*(Real.sqrt L)^2 := by ring
       _ = ((3*Real.sqrt 3*coarseTrajectoryA*Cstar)*(J:ℝ)^4)*(h*L) := by rw [hs]; ring
       _ = ((3*Real.sqrt 3*coarseTrajectoryA*Cstar)*(J:ℝ)^4)*(1/b^4) := by rw [p.product]
       _ ≤ b^3*(1/b^4) := mul_le_mul_of_nonneg_right hcoef (by positivity)
       _ = 1/b := by field_simp

/-- The common-centre budget is uniformly small in the actual intrinsic scale. -/
theorem Dbar_le : coarseTrajectoryDbar J b d1 h L Cstar ≤ 400*(J:ℝ)^3*d1 := by
  have hb := p.b_pos
  have hj := p.J_cube
  have hd : 0 ≤ d1 := le_trans (by norm_num) p.intrinsic
  have hq : coarseTrajectoryQ J b*(12*L) ≤ 192*(J:ℝ)^3*d1 := by
    unfold coarseTrajectoryQ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hb).mpr
    have hm := mul_le_mul_of_nonneg_left p.tolerance_upper
      (by positivity : (0:ℝ)≤192*(J:ℝ)^3)
    nlinarith
  have hdelta := p.delta_sq_le
  unfold coarseTrajectoryDbar positiveTrajectoryBudget
  nlinarith [mul_le_mul_of_nonneg_right hj hd]
end SqrtDiffusion.Parameters.CoarseTrajectoryScale
