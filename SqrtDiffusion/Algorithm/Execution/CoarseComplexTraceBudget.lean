import SqrtDiffusion.Algorithm.Execution.CoarseComplexTraceBound

/-! # The unchanged source calibration absorbs the signed coefficient budget -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters

theorem interpolationRemainderConstant_two_ge_134 :
    134 ≤ interpolationRemainderConstant 2 := by
  unfold interpolationRemainderConstant
  nlinarith [Real.exp_pos (1+2),sq_nonneg (Real.exp (1+2))]

theorem coarseTraceJeffreysConstant_le : coarseTraceJeffreysConstant≤460817920000/333 := by
  unfold coarseTraceJeffreysConstant
  rw [weightedEulerRadius_eq]
  have h := weightedEulerPartitionConstant_le
  norm_num
  linarith

namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

private theorem signed_coefficient_budget :
    286654464*interpolationRemainderConstant 2*Cstar^2*(J:ℝ)^3≤b := by
  have hb := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.1
  rwa [coarseTrajectoryA_sq] at hb

/-- The first trace term fits using the same squared coefficient margin. -/
theorem signed_trace_jeffreys_allowance (hC : 32≤Cstar) :
    54*Cstar*h*(J:ℝ)^2*(4*coarseTraceJeffreysConstant/(h*b))≤1/8 := by
  have hb := p.b_pos
  have hh := p.step_pos
  have hj := p.J_real
  have hc := interpolationRemainderConstant_two_ge_134
  have hconst : 1728*coarseTraceJeffreysConstant≤286654464*interpolationRemainderConstant 2*Cstar*(J:ℝ) := by
    have hlow : (286654464:ℝ)*134*32*2≤286654464*interpolationRemainderConstant 2*Cstar*(J:ℝ) := by gcongr
    have hup := coarseTraceJeffreysConstant_le
    linarith
  have hmul := mul_le_mul_of_nonneg_right hconst (by positivity : 0≤Cstar*(J:ℝ)^2)
  have hbudget := (signed_coefficient_budget p)
  have hfinal : 1728*coarseTraceJeffreysConstant*Cstar*(J:ℝ)^2≤b := by nlinarith [hmul]
  calc
    _ = 216*Cstar*(J:ℝ)^2*coarseTraceJeffreysConstant/b := by field_simp; ring
    _ ≤ 1/8 := (div_le_iff₀ hb).mpr (by nlinarith)

/-- The bilinear square and correction pairing fit without a new calibration. -/
theorem signed_trace_mean_allowance (hC : 32≤Cstar) :
    54*Cstar*h*(J:ℝ)^2*((2+864*(J:ℝ))*(coarseTrajectoryFieldBound J b L)^2)≤1/8 := by
  let C := interpolationRemainderConstant 2
  let j := (J:ℝ)
  have hc : 134≤C := interpolationRemainderConstant_two_ge_134
  have hj : 2≤j := p.J_real
  have hb := p.b_pos
  have hh := p.step_pos
  have hL := p.tolerance_pos
  have hFsq : (coarseTrajectoryFieldBound J b L)^2=98304*C*j^4*(L/b) := by
    dsimp [C,j]
    unfold coarseTrajectoryFieldBound
    have hC0 : 0≤6*interpolationRemainderConstant 2 := by dsimp [C] at hc; positivity
    simp only [mul_pow,Real.sq_sqrt hC0,Real.sq_sqrt (div_nonneg hL.le hb.le)]
    ring
  have hred : 54*Cstar*h*j^2*((2+864*j)*(coarseTrajectoryFieldBound J b L)^2)=
      5308416*C*Cstar*(2+864*j)*j^6/b^5 := by
    rw [hFsq]
    calc _ = 5308416*C*Cstar*(2+864*j)*j^6*(h*L)/b := by ring
         _ = _ := by rw [p.product]; field_simp
  have hj7 : j^7≤b^3 := by
    calc _ ≤ j^9 := pow_le_pow_right₀ (by linarith : 1≤j) (by decide)
         _ = (j^3)^3 := by ring
         _ ≤ b^3 := pow_le_pow_left₀ (by positivity) p.J_cube_le_b 3
  have hnum : 4591779840≤286654464*Cstar := by linarith
  have hbig : 8*4591779840*C*Cstar≤b^2 := by
    calc _ ≤ 8*(286654464*Cstar)*C*Cstar := by gcongr
         _ ≤ 286654464*C*Cstar^2*j^3 := by
           have hm := mul_le_mul_of_nonneg_left p.J_cube (by positivity : 0≤286654464*C*Cstar^2)
           nlinarith [hm]
         _ ≤ b := (signed_coefficient_budget p)
         _ ≤ b^2 := le_self_pow₀ p.large.le (by decide)
  rw [hred]
  calc _ ≤ 4591779840*C*Cstar*j^7/b^5 := by
         apply div_le_div_of_nonneg_right _ (by positivity)
         have ht : 2+864*j≤865*j := by linarith
         have hm := mul_le_mul_of_nonneg_right ht (by positivity : 0≤5308416*C*Cstar*j^6)
         nlinarith [hm]
       _ ≤ 4591779840*C*Cstar*b^3/b^5 := by gcongr
       _ = 4591779840*C*Cstar/b^2 := by field_simp
       _ ≤ 1/8 := (div_le_iff₀ (pow_pos hb 2)).mpr (by nlinarith)

/-- The scalar covariance traces fit their actual intrinsic budgets. -/
theorem signed_trace_covariance_allowance (hC : 32≤Cstar) :
    54*Cstar*h*(J:ℝ)^2*(3*h*(38400*coarseTrajectoryDbar J b d1 h L Cstar+4*(512*d1)))≤1/8 := by
  let C := interpolationRemainderConstant 2
  let j := (J:ℝ)
  have hc : 134≤C := interpolationRemainderConstant_two_ge_134
  have hj : 2≤j := p.J_real
  have hb := p.b_pos
  have hh := p.step_pos
  have hd : 0≤d1 := by linarith [p.intrinsic]
  have htrace : 38400*coarseTrajectoryDbar J b d1 h L Cstar+4*(512*d1)≤15360256*j^3*d1 := by
    have hm := mul_le_mul_of_nonneg_right p.J_cube (by positivity : 0≤256*d1)
    nlinarith [p.Dbar_le]
  have hj5 : j^5≤b^2 := by
    calc _ ≤ j^6 := pow_le_pow_right₀ (by linarith : 1≤j) (by decide)
         _ = (j^3)^2 := by ring
         _ ≤ b^2 := pow_le_pow_left₀ (by positivity) p.J_cube_le_b 2
  have hnum : 2488361472≤286654464*C*Cstar := by
    have hl : (286654464:ℝ)*134*32≤286654464*C*Cstar := by gcongr
    linarith
  have hbig : 8*2488361472*Cstar≤b^3 := by
    calc _ ≤ 8*(286654464*C*Cstar)*Cstar := by gcongr
         _ ≤ 286654464*C*Cstar^2*j^3 := by
           have hm := mul_le_mul_of_nonneg_left p.J_cube (by positivity : 0≤286654464*C*Cstar^2)
           nlinarith [hm]
         _ ≤ b := (signed_coefficient_budget p)
         _ ≤ b^3 := le_self_pow₀ p.large.le (by decide)
  calc _ ≤ 2488361472*Cstar*j^5*(h^2*d1) := by
         have hm := mul_le_mul_of_nonneg_left htrace (by positivity : 0≤162*Cstar*h^2*j^2)
         nlinarith [hm]
       _ ≤ 2488361472*Cstar*j^5*(1/b^5) := mul_le_mul_of_nonneg_left p.step_square (by positivity)
       _ ≤ 2488361472*Cstar*b^2*(1/b^5) := by gcongr
       _ = 2488361472*Cstar/b^3 := by field_simp
       _ ≤ 1/8 := (div_le_iff₀ (pow_pos hb 3)).mpr (by nlinarith)

/-- The Frobenius covariance/Jacobian pairing fits its vanishing time scale. -/
theorem signed_trace_jacobian_allowance (hC : 32≤Cstar) :
    54*Cstar*h*(J:ℝ)^2*(75840000000*(J:ℝ)*h*L^2)≤1/8 := by
  let C := interpolationRemainderConstant 2
  let j := (J:ℝ)
  have hc : 134≤C := interpolationRemainderConstant_two_ge_134
  have hj : 2≤j := p.J_real
  have hb := p.b_pos
  have hb2 : 2≤b := by linarith [p.J_cube_le_b,p.J_cube]
  have hb7 : (128:ℝ)≤b^7 := by convert pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hb2 7 using 1; norm_num
  have hnum : 8*4095360000000≤286654464*C*Cstar*128 := by
    have hl : (286654464:ℝ)*134*32*128≤286654464*C*Cstar*128 := by gcongr
    linarith
  have hbig : 8*4095360000000*Cstar*j^3≤b^8 := by
    calc _ ≤ (286654464*C*Cstar*128)*Cstar*j^3 := by gcongr
         _ = (286654464*C*Cstar^2*j^3)*128 := by ring
         _ ≤ (286654464*C*Cstar^2*j^3)*b^7 := mul_le_mul_of_nonneg_left hb7 (by positivity)
         _ ≤ b*b^7 := mul_le_mul_of_nonneg_right (signed_coefficient_budget p) (by positivity)
         _ = b^8 := by ring
  have heq : 54*Cstar*h*j^2*(75840000000*j*h*L^2)=4095360000000*Cstar*j^3/b^8 := by
    calc _ = 4095360000000*Cstar*j^3*(h*L)^2 := by ring
         _ = _ := by rw [p.product]; field_simp
  rw [heq]
  exact (div_le_iff₀ (pow_pos hb 8)).mpr (by nlinarith)

/-- Exact source allowance, with no strengthened count, width, or acceptance guard. -/
theorem signed_trace_allowance (hC : 32≤Cstar) :
    54*Cstar*h*(J:ℝ)^2*coarseTraceBudget J b d1 h L Cstar≤1/2 := by
  have h1 := signed_trace_jeffreys_allowance p hC
  have h2 := signed_trace_mean_allowance p hC
  have h3 := signed_trace_covariance_allowance p hC
  have h4 := signed_trace_jacobian_allowance p hC
  unfold coarseTraceBudget
  nlinarith

end CoarseTrajectoryScale
end SqrtDiffusion.Algorithm.Execution
