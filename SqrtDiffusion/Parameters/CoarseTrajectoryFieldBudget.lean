import SqrtDiffusion.Parameters.CoarseTrajectoryTiltBudget

/-! # The single constant-54 coefficient step fits the prescribed auxiliary displacement -/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

def coarseTrajectoryFieldBound (J : ℕ) (b L : ℝ) : ℝ :=
  128*Real.sqrt (6*interpolationRemainderConstant 2)*(J:ℝ)^2*Real.sqrt (L/b)

theorem coarseTrajectoryDelta_eq_scaled_field (J : ℕ) (b h L Cstar : ℝ) :
    Cstar*h*(J:ℝ)^2*(54*coarseTrajectoryFieldBound J b L) =
      coarseTrajectoryDelta J b h L Cstar := by
  unfold coarseTrajectoryDelta coarseTrajectoryFieldBound coarseTrajectoryA
  ring

namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem field_bound :
    2*Real.sqrt (128*interpolationRemainderConstant 2*coarseTrajectoryQ J b*(12*L)) ≤
      coarseTrajectoryFieldBound J b L := by
  have hb := p.b_pos
  have hL := p.tolerance_pos
  have hC : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hQ := p.Q_pos
  have hs1 := Real.sq_sqrt (by positivity : (0:ℝ)≤128*interpolationRemainderConstant 2*coarseTrajectoryQ J b*(12*L))
  have hs2 := Real.sq_sqrt (by positivity : (0:ℝ)≤6*interpolationRemainderConstant 2)
  have hs3 := Real.sq_sqrt (by positivity : (0:ℝ)≤L/b)
  have hj : (J:ℝ)^3 ≤ (J:ℝ)^4 :=
    pow_le_pow_right₀ (le_trans (by norm_num) p.J_real) (by decide)
  have hm := mul_le_mul_of_nonneg_left hj
    (by positivity : (0:ℝ)≤98304*interpolationRemainderConstant 2*(L/b))
  apply (sq_le_sq₀ (by positivity) (by unfold coarseTrajectoryFieldBound; positivity)).mp
  calc _ = 98304*interpolationRemainderConstant 2*(J:ℝ)^3*(L/b) := by
         rw [mul_pow, hs1]
         unfold coarseTrajectoryQ
         ring
       _ ≤ 98304*interpolationRemainderConstant 2*(J:ℝ)^4*(L/b) := by nlinarith [hm]
       _ = (coarseTrajectoryFieldBound J b L)^2 := by
         unfold coarseTrajectoryFieldBound
         simp only [mul_pow, hs2, hs3]
         ring
end CoarseTrajectoryScale
end SqrtDiffusion.Parameters
