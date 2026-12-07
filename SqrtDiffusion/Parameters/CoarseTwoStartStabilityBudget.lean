import SqrtDiffusion.Parameters.CoarseFirstAuxiliaryJacobianBudget

/-! The unchanged source scale pays the actual weighted coefficient recurrence and auxiliary gap. -/
noncomputable section
namespace SqrtDiffusion.Parameters

/-- Exact feedback coefficient of the accepted finite weighted recurrence. -/
def coarseCoefficientFeedback (J : ℕ) (h L : ℝ) : ℝ := 165888*(J:ℝ)^2*h*L

/-- Exact starting-gap forcing coefficient, with the centered-mean correction retained. -/
def coarseCoefficientForcing (J : ℕ) (h L : ℝ) : ℝ := 41472*(J:ℝ)^2*L*(6+9216*h*L)

namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- A source-derived margin pays the feedback and the uniform previous-row contribution. -/
theorem coefficient_sum_step_margin (hC : 32≤Cstar) : 2322432*(J:ℝ)^2*h*L≤1 := by
  have hh := p.step_pos
  have hL := p.tolerance_pos
  have hg : 0≤h*(J:ℝ)^2*L := by positivity
  have hc := mul_le_mul_of_nonneg_right hC hg
  have hm := p.firstAuxiliary_derivative_margin
  nlinarith

theorem coefficient_hL_margin (hC : 32≤Cstar) : 9216*h*L≤1 := by
  have hm := p.coefficient_sum_step_margin hC
  have hh := p.step_pos
  have hL := p.tolerance_pos
  have hj := p.J_real
  have hj2 : 1≤(J:ℝ)^2 := by nlinarith
  have hx := mul_le_mul_of_nonneg_right hj2 (by positivity : 0≤h*L)
  nlinarith

theorem coefficient_feedback_nonneg : 0≤coarseCoefficientFeedback J h L := by
  unfold coarseCoefficientFeedback
  have := p.step_pos; have := p.tolerance_pos
  positivity

/-- No additional contraction or numerical smallness hypothesis is introduced. -/
theorem coefficient_feedback_le_half (hC : 32≤Cstar) : coarseCoefficientFeedback J h L≤1/2 := by
  have hm := p.coefficient_sum_step_margin hC
  have hh := p.step_pos; have hL := p.tolerance_pos
  unfold coarseCoefficientFeedback
  nlinarith [show 0≤(J:ℝ)^2*h*L by positivity]

theorem coefficient_forcing_nonneg : 0≤coarseCoefficientForcing J h L := by
  unfold coarseCoefficientForcing
  have := p.step_pos; have := p.tolerance_pos
  positivity

theorem coefficient_forcing_le (hC : 32≤Cstar) :
    coarseCoefficientForcing J h L≤290304*(J:ℝ)^2*L := by
  have hb := p.coefficient_hL_margin hC
  have hL := p.tolerance_pos
  unfold coarseCoefficientForcing
  calc _ ≤ 41472*(J:ℝ)^2*L*7 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
       _ = _ := by ring

/-- The actual original auxiliary scaling is paid once by the existing stronger margin. -/
theorem coefficient_auxiliary_margin : 331776*Cstar*h*(J:ℝ)^2*L≤1/2 := by
  have hm := p.firstAuxiliary_derivative_margin
  have := p.auxiliary_nonneg; have := p.step_pos; have := p.tolerance_pos
  nlinarith [show 0≤Cstar*h*(J:ℝ)^2*L by positivity]

end CoarseTrajectoryScale
end SqrtDiffusion.Parameters
