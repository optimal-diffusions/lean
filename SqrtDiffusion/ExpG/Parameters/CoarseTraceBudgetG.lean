import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseThetaBudgets
import SqrtDiffusion.Algorithm.Execution.CoarseComplexTraceBudget

/-! # The signed trace budget with the factor `1/θ` in the moment terms

`Algorithm.Execution.coarseTraceBudget` contains `38400 Dbar + 4 (512 d₁)`, the bounds `1200 Dbar/θ + 4 (16 d₁/θ)` at `θ = 1/32`
of the hull-curve trace and the starting trace.  The version below keeps `θ` and is paid by the same schedule margin
(`b ≥ 8 · 286654464 · C(2) · C_*² · J³`) with a loss of at most `10⁶/32`. -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters SqrtDiffusion.Posterior

/-- The signed trace budget at the exponent `ϑ`. -/
def coarseTraceBudget (ϑ : ℝ) (J : ℕ) (b d1 h L Cstar : ℝ) : ℝ :=
  4*coarseTraceJeffreysConstant/(h*b) +
    (2+864*(J:ℝ))*(coarseTrajectoryFieldBound J b L)^2 +
    3*h*(1200/ϑ*coarseTrajectoryDbar J b d1 h L Cstar+4*(16*d1/ϑ)) +
    75840000000*(J:ℝ)*h*L^2

namespace CoarseTrajectoryScale
variable {ϑ : ℝ} {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
include p

theorem signed_coefficient_budget' :
    286654464*interpolationRemainderConstant 2*Cstar^2*(J:ℝ)^3≤b := by
  have hb := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.1
  rwa [coarseTrajectoryA_sq] at hb

theorem signed_trace_covariance_allowance (hC : 32≤Cstar) :
    54*Cstar*h*(J:ℝ)^2*(3*h*(1200/ϑ*coarseTrajectoryDbar J b d1 h L Cstar+4*(16*d1/ϑ)))≤1/8 := by
  let C := interpolationRemainderConstant 2
  let j := (J:ℝ)
  have hc : 134≤C := interpolationRemainderConstant_two_ge_134
  have hj : 2≤j := p.J_real
  have hb := p.b_pos
  have hh := p.step_pos
  have hd : 0≤d1 := by linarith [p.intrinsic]
  have hθ := p.theta_pos
  have hlo : 1 / 1000000 ≤ ϑ := by have := p.theta_lo; unfold thetaLo at this; linarith
  have hinv : 1/ϑ ≤ 1000000 := by rw [div_le_iff₀ hθ]; linarith
  have hD := p.Dbar_nonneg
  have htrace : 1200/ϑ*coarseTrajectoryDbar J b d1 h L Cstar+4*(16*d1/ϑ)≤481000000000*j^3*d1 := by
    have e : 1200/ϑ*coarseTrajectoryDbar J b d1 h L Cstar+4*(16*d1/ϑ) =
        (1/ϑ)*(1200*coarseTrajectoryDbar J b d1 h L Cstar+64*d1) := by ring
    rw [e]
    have h1 : 1200*coarseTrajectoryDbar J b d1 h L Cstar+64*d1 ≤ 481000*j^3*d1 := by
      have hm := mul_le_mul_of_nonneg_right p.J_cube hd
      nlinarith [p.Dbar_le]
    calc _ ≤ 1000000*(481000*j^3*d1) :=
          mul_le_mul hinv h1 (by positivity) (by norm_num)
      _ = _ := by ring
  have hj5 : j^5≤b^2 := by
    calc _ ≤ j^6 := pow_le_pow_right₀ (by linarith : 1≤j) (by decide)
         _ = (j^3)^2 := by ring
         _ ≤ b^2 := pow_le_pow_left₀ (by positivity) p.J_cube_le_b 2
  have hnum : 2488361472≤286654464*C*Cstar := by
    have hl : (286654464:ℝ)*134*32≤286654464*C*Cstar := by gcongr
    linarith
  have hbig : 8*2488361472*Cstar≤b := by
    calc _ ≤ 8*(286654464*C*Cstar)*Cstar := by gcongr
         _ ≤ 286654464*C*Cstar^2*j^3 := by
           have hm := mul_le_mul_of_nonneg_left p.J_cube (by positivity : 0≤286654464*C*Cstar^2)
           nlinarith [hm]
         _ ≤ b := p.signed_coefficient_budget'
  have hb8 := p.b_large
  have hb3 : 8*2488361472*Cstar*(800000000^2) ≤ b^3 := by
    calc _ ≤ b*(800000000^2) := by gcongr
         _ ≤ b*b^2 := by gcongr
         _ = b^3 := by ring
  calc _ ≤ 77922000000000*Cstar*j^5*(h^2*d1) := by
         have hm := mul_le_mul_of_nonneg_left htrace (by positivity : 0≤162*Cstar*h^2*j^2)
         have e : 54*Cstar*h*j^2*(3*h*(1200/ϑ*coarseTrajectoryDbar J b d1 h L Cstar+4*(16*d1/ϑ))) =
             162*Cstar*h^2*j^2*(1200/ϑ*coarseTrajectoryDbar J b d1 h L Cstar+4*(16*d1/ϑ)) := by ring
         rw [e]
         refine hm.trans (le_of_eq ?_)
         ring
       _ ≤ 77922000000000*Cstar*j^5*(1/b^5) := by
         have := mul_le_mul_of_nonneg_left p.step_square (by positivity : (0:ℝ)≤77922000000000*Cstar*j^5)
         linarith
       _ ≤ 77922000000000*Cstar*b^2*(1/b^5) := by gcongr
       _ = 77922000000000*Cstar/b^3 := by field_simp
       _ ≤ 1/8 := (div_le_iff₀ (pow_pos hb 3)).mpr (by nlinarith)

theorem signed_trace_allowance (hC : 32≤Cstar) :
    54*Cstar*h*(J:ℝ)^2*coarseTraceBudget ϑ J b d1 h L Cstar≤1/2 := by
  have h1 := SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryScale.signed_trace_jeffreys_allowance
    p.toCoarseTrajectoryScale hC
  have h2 := SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryScale.signed_trace_mean_allowance
    p.toCoarseTrajectoryScale hC
  have h3 := p.signed_trace_covariance_allowance hC
  have h4 := SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryScale.signed_trace_jacobian_allowance
    p.toCoarseTrajectoryScale hC
  unfold coarseTraceBudget
  nlinarith

end CoarseTrajectoryScale
end SqrtDiffusion.RhoJ.ExpG
