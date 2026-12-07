import SqrtDiffusion.Parameters.CoarseFrobeniusMargins

/-! # Actual schedule pays the remaining logarithmic nodal-operator factor

The weaker scalar CoarseTrajectoryScale records only a cubic node budget.
Here the genuine schedule identity L2=L1^CL2, CL2≥4, gives a data-independent
constant in terms of the already fixed C0; no calibration is strengthened.
-/
noncomputable section
namespace SqrtDiffusion.Parameters.Common
open Predictor Posterior

/-- A fixed-source-constant bound, independent of problem data and dimension. -/
theorem coarseCandidateDensity_trace_budget (p : Common) (hpow : 4≤p.constants.CL2) :
    lebesgueLog (p.J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ p.J p.L2)≤
      624*interpolationRemainderConstant 2*(p.constants.C0+1)^4 := by
  have hC : 0 ≤ interpolationRemainderConstant 2 := by linarith [one_le_interpolationRemainderConstant_two]
  have hJ0 : (0:ℝ)≤p.J := Nat.cast_nonneg _
  have hJ := pow_le_pow_left₀ hJ0 p.dispatch_J_le 4
  have hL : p.L1^4≤p.L2 := pow_le_pow_right₀ p.one_lt_L1.le hpow
  have hΛ := (coarse_lebesgueLog_bounds p.two_le_J).2
  calc
    _ ≤ (3*(p.J:ℝ))*(13*interpolationRemainderConstant 2*coarseTrajectoryQ p.J p.L2) :=
      mul_le_mul_of_nonneg_right hΛ (by unfold coarseTrajectoryQ; have := p.L2_pos; positivity)
    _ = (624*interpolationRemainderConstant 2*(p.J:ℝ)^4)/p.L2 := by
      unfold coarseTrajectoryQ; ring
    _ ≤ 624*interpolationRemainderConstant 2*(p.constants.C0+1)^4 := by
      apply (div_le_iff₀ p.L2_pos).2
      calc
        _ ≤ 624*interpolationRemainderConstant 2*((p.constants.C0+1)*p.L1)^4 := by gcongr
        _ = (624*interpolationRemainderConstant 2*(p.constants.C0+1)^4)*p.L1^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)

end SqrtDiffusion.Parameters.Common
