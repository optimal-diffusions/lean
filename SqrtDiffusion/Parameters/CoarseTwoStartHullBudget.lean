import SqrtDiffusion.Parameters.CoarseAuxiliaryCollisionBudget

/-! # The unchanged source scale pays the combined two-start hull budget

The fixed `100000000` component of `coarseTrajectoryB` already controls the
combined cardinality bound `2 + 4 * J^2`. No calibration constant is changed.
-/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ}
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The existing fixed component of the source calibration. -/
theorem two_start_hull_cubic_budget : 100000000 * (J : ℝ)^3 ≤ b :=
  p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.2.2.1

/-- The source budget pays the combined two-start hull cardinality. -/
theorem two_start_hull_cardinality_budget : 14400 * (2 + 4 * (J : ℝ)^2) ≤ b := by
  have hpower : (J : ℝ)^2 ≤ (J : ℝ)^3 :=
    pow_le_pow_right₀ (by linarith [p.J_real]) (by norm_num)
  have hc := p.two_start_hull_cubic_budget
  have hj := p.J_cube
  nlinarith

/-- The exact square-root guard required for combined two-start normalization. -/
theorem two_start_hull_normalization_budget :
    12 * Real.sqrt ((2 + 4 * (J : ℝ)^2) * (25 / b)) ≤ 1 / 2 := by
  have hratio : (2 + 4 * (J : ℝ)^2) * (25 / b) ≤ (1 / 24 : ℝ)^2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ p.b_pos).2
    nlinarith [p.two_start_hull_cardinality_budget]
  have hsqrt := (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 24)).2 hratio
  linarith

/-- The pairwise-mean covariance consumer's scalar proximity guard. -/
theorem two_start_pairwise_mean_budget : 25 / b ≤ (1 / 16 : ℝ) := by
  apply (div_le_iff₀ p.b_pos).2
  nlinarith [p.two_start_hull_cardinality_budget, sq_nonneg (J : ℝ)]

/-- The pairwise-mean covariance consumer's large-scale guard. -/
theorem two_start_pairwise_scale : (200 : ℝ) ≤ b := by
  nlinarith [p.two_start_hull_cardinality_budget, sq_nonneg (J : ℝ)]

/-- The collision loss fits the same inverse-scale two-start budget. -/
theorem two_start_collision_budget : 1 / (3 * b^2) ≤ 1 / b := by
  have hb : b ≤ 3 * b^2 := by nlinarith [p.large, sq_nonneg (b - 1)]
  exact div_le_div_of_nonneg_left (by norm_num) p.b_pos hb

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
