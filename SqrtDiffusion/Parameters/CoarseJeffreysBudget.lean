import SqrtDiffusion.Parameters.CoarseTrajectoryTiltBudget

/-! # Original scalar margins give time-resolved real Jeffreys and trace budgets

The constants 5 and 10 are consequences of the existing epsilon-square guard;
no calibration or schedule constant is changed.
-/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open Posterior
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The actual quadratic centered-tilt remainder is absorbed while retaining τ/h. -/
theorem realJeffreys_time_budget {τ : ℝ} (hτ0 : 0≤τ) (hτ1 : τ≤h) :
    (2/3)*(τ/h)*coarseTrajectoryQ J b +
      1792*(17*τ*h*coarseTrajectoryDbar J b d1 h L Cstar/(1/80))^2 ≤
        5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*(τ/h) := by
  let r := τ/h
  let E := 34*h^2*coarseTrajectoryDbar J b d1 h L Cstar/(1/80)
  have hr0 : 0≤r := div_nonneg hτ0 p.step_pos.le
  have hr1 : r≤1 := (div_le_one p.step_pos).2 hτ1
  have he : 3584*E^2≤32*interpolationRemainderConstant 2*coarseTrajectoryQ J b := p.epsilon_sq_guard
  have hrem : 1792*(17*τ*h*coarseTrajectoryDbar J b d1 h L Cstar/(1/80))^2 = 448*r^2*E^2 := by
    dsimp [r,E]
    field_simp
    ring
  have hrsq : r^2≤r := by nlinarith
  have hcost : 448*r^2*E^2≤4*interpolationRemainderConstant 2*coarseTrajectoryQ J b*r := by
    have hfirst := mul_le_mul_of_nonneg_left hrsq (show 0≤448*E^2 by positivity)
    have hsecond := mul_le_mul_of_nonneg_right he hr0
    nlinarith
  have hC := one_le_interpolationRemainderConstant_two
  have hQ := p.Q_pos.le
  have hlinear : (2/3)*r*coarseTrajectoryQ J b≤ interpolationRemainderConstant 2*coarseTrajectoryQ J b*r := by
    have hcr := mul_le_mul_of_nonneg_right hC (mul_nonneg hQ hr0)
    nlinarith
  rw [hrem]
  change (2/3)*r*coarseTrajectoryQ J b+448*r^2*E^2≤_
  linarith

omit p in
/-- The apparent pole costs at most 2/τ at a genuine positive real panel time. -/
theorem realJeffreys_exp_ratio_le {τ : ℝ} (hτ : 0<τ) (hτh : τ≤h) (h3 : 3*h≤Real.log 2) :
    Real.exp τ/(Real.exp τ-1)≤2/τ := by
  have he0 : 0<Real.exp τ-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ)
  have he1 : Real.exp τ≤2 := (Real.exp_le_exp.mpr (by linarith)).trans_eq
    (Real.exp_log (by norm_num))
  have he2 := Real.add_one_le_exp τ
  apply (div_le_div_iff₀ he0 hτ).2
  nlinarith

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
