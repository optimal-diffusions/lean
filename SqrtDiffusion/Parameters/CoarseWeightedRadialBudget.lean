import SqrtDiffusion.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.Posterior.WeightedEulerTiltPartition

/-! # Original coarse-scale margins for the weighted Euler radial disk

These scalar inequalities use the existing constants-only trajectory calibration.
They do not change the source scale or assume a partition or Jeffreys bound.
-/
noncomputable section
namespace SqrtDiffusion.Posterior

/-- A numerical bound for the literal sector-three partition constant. -/
theorem weightedEulerPartitionConstant_le : weightedEulerPartitionConstant ≤ 900000 := by
  have he : Real.exp (4:ℝ) ≤ 81 := by
    calc Real.exp (4:ℝ) = (Real.exp 1)^4 := by
           rw [← Real.exp_nat_mul]
           norm_num
         _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
         _ = 81 := by norm_num
  have he2 := pow_le_pow_left₀ (Real.exp_pos 4).le he 2
  norm_num [weightedEulerPartitionConstant, interpolationRemainderConstant]
  nlinarith

end SqrtDiffusion.Posterior
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open SqrtDiffusion.Posterior
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The original node count and fixed budget already exceed the radial disk margin. -/
theorem weightedEuler_scale_lower : 800000000 ≤ b := by
  have hbig := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.2.2.1
  have hj := p.J_cube
  nlinarith

/-- Retain the exact squared-step power before discharging the Euler tilt. -/
theorem weightedEuler_scaled_Dbar_le :
    h^2*b*coarseTrajectoryDbar J b d1 h L Cstar/(1/80) ≤ 32000*(J:ℝ)^3/b^4 := by
  have hb := p.b_pos
  calc _ ≤ (80*b*h^2)*(400*(J:ℝ)^3*d1) := by
         have hD := mul_le_mul_of_nonneg_left p.Dbar_le
           (by positivity : (0:ℝ) ≤ 80*b*h^2)
         nlinarith
       _ = (32000*b*(J:ℝ)^3)*(h^2*d1) := by ring
       _ ≤ (32000*b*(J:ℝ)^3)*(1/b^5) :=
         mul_le_mul_of_nonneg_left p.step_square (by positivity)
       _ = _ := by field_simp

/-- No extra Euler-smallness premise is needed for the weighted radial disk. -/
theorem weightedEuler_Dbar_guard :
    h^2*b*coarseTrajectoryDbar J b d1 h L Cstar/(1/80) ≤ 1 := by
  have hb := p.b_pos
  have hb0 := p.weightedEuler_scale_lower
  have hpow : b^2 ≤ b^4 := pow_le_pow_right₀ p.large.le (by decide)
  have hj := p.J_cube_le_b
  apply p.weightedEuler_scaled_Dbar_le.trans
  apply (div_le_iff₀ (pow_pos hb 4)).mpr
  nlinarith

/-- The generic weighted disk guard follows from the unchanged original budget. -/
theorem weightedEuler_disk_guard : (8*weightedEulerPartitionConstant+1088)/b ≤ 1/16 := by
  have hb := p.b_pos
  have hC := weightedEulerPartitionConstant_le
  have hlarge := p.weightedEuler_scale_lower
  apply (div_le_iff₀ hb).mpr
  nlinarith

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
