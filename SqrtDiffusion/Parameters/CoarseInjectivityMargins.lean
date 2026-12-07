import SqrtDiffusion.Parameters.CoarseFrobeniusMargins
import SqrtDiffusion.Predictor.DirectEndpointChordInjectivity

/-! # Existing source calibration supplies the real candidate injectivity margins

No constant is raised. The already reserved squared coefficient budget controls
both own-start Hellinger and the collision-dependent target-time budget.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Predictor Posterior

/-- Exact relation between the existing coefficient constant and interpolation constant. -/
theorem coarseTrajectoryA_sq :
    coarseTrajectoryA^2 = 286654464 * interpolationRemainderConstant 2 := by
  have hC : 0 ≤ 6*interpolationRemainderConstant 2 :=
    mul_nonneg (by norm_num) (by linarith [one_le_interpolationRemainderConstant_two])
  unfold coarseTrajectoryA
  rw [mul_pow, Real.sq_sqrt hC]
  ring

namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ}
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- A component already present in the fixed source budget, with its auxiliary factor removed. -/
theorem injectivity_coefficient_budget (hC : 1 ≤ Cstar) :
    coarseTrajectoryA^2*(J:ℝ)^3 ≤ b := by
  have hc := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.1
  have hsq : 1 ≤ Cstar^2 := by nlinarith
  calc _ ≤ coarseTrajectoryA^2*Cstar^2*(J:ℝ)^3 := by
         exact mul_le_mul_of_nonneg_right
           (by nlinarith [sq_nonneg coarseTrajectoryA] : coarseTrajectoryA^2 ≤ coarseTrajectoryA^2*Cstar^2)
           (pow_nonneg (Nat.cast_nonneg J) 3)
       _ ≤ b := hc

/-- The actual latent own-start Hellinger supplier fits the precise endpoint-chord guard. -/
theorem injectivity_own_start_budget (hC : 1 ≤ Cstar) :
    64*interpolationRemainderConstant 2*coarseTrajectoryQ J b ≤ 1/144 := by
  have hc := p.injectivity_coefficient_budget hC
  rw [coarseTrajectoryA_sq] at hc
  have hj : 0 ≤ interpolationRemainderConstant 2*(J:ℝ)^3 := by
    have := one_le_interpolationRemainderConstant_two
    positivity
  unfold coarseTrajectoryQ
  rw [← mul_div_assoc]
  apply (div_le_iff₀ p.b_pos).2
  nlinarith

/-- Squaring the causal field estimate uses exactly the pre-existing coefficient scale. -/
theorem injectivity_field_sq :
    (coarseTrajectoryFieldBound J b L)^2 =
      coarseTrajectoryA^2 / 2916 * (J:ℝ)^4 * (L/b) := by
  have hC : 0 ≤ 6*interpolationRemainderConstant 2 :=
    mul_nonneg (by norm_num) (by linarith [one_le_interpolationRemainderConstant_two])
  unfold coarseTrajectoryFieldBound coarseTrajectoryA
  simp only [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (div_nonneg p.tolerance_pos.le p.b_pos.le)]
  ring

/-- A whole-step budget for the squared causal displacement coefficient. -/
theorem injectivity_causal_budget (hC : 1 ≤ Cstar) :
    (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2*h ≤ 1/324 := by
  have hlam := (coarse_lebesgueLog_bounds p.nodes).2
  have hlam0 := lebesgueLog_nonneg (J-1)
  have hlam2 := pow_le_pow_left₀ hlam0 hlam 2
  have hc := p.injectivity_coefficient_budget hC
  have hj := p.J_cube_le_b
  have hb : 0 < b := p.b_pos
  have hA : 0 ≤ coarseTrajectoryA^2 := sq_nonneg _
  have hJ : 0 ≤ (J:ℝ)^3 := pow_nonneg (Nat.cast_nonneg J) 3
  have hprod := mul_le_mul hc hj hJ hb.le
  have hb5 : b^2 ≤ b^5 := pow_le_pow_right₀ p.large.le (by norm_num)
  calc
    _ = (lebesgueLog (J-1))^2 * (coarseTrajectoryA^2 / 2916) *
        (J:ℝ)^4 / b^5 := by
      rw [mul_pow, p.injectivity_field_sq]
      calc _ = (lebesgueLog (J-1))^2 * (coarseTrajectoryA^2 / 2916) *
          (J:ℝ)^4 * (h*L) / b := by ring
           _ = _ := by rw [p.product]; field_simp
    _ ≤ (3*(J:ℝ))^2 * (coarseTrajectoryA^2 / 2916) * (J:ℝ)^4 / b^5 := by
      gcongr
    _ = (coarseTrajectoryA^2*(J:ℝ)^3*(J:ℝ)^3) / (324*b^5) := by ring
    _ ≤ (b*b)/(324*b^5) := by gcongr
    _ ≤ 1/324 := by
      apply (div_le_iff₀ (by positivity : 0 < 324*b^5)).2
      nlinarith

/-- The collision bound preserves the target-time factor, including arbitrarily small positive times. -/
theorem injectivity_collision_budget (hC : 1 ≤ Cstar) {τ : ℝ}
    (hτ : 0 < τ) (hτh : τ ≤ h) :
    (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*τ)^2 /
      (Real.exp τ-1) ≤ 1/144 := by
  have he : τ ≤ Real.exp τ-1 := by linarith [Real.add_one_le_exp τ]
  have hepos : 0 < Real.exp τ-1 := hτ.trans_le he
  have hbase := p.injectivity_causal_budget hC
  calc
    _ ≤ (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*τ)^2 / τ :=
      div_le_div_of_nonneg_left (sq_nonneg _) hτ he
    _ = (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2*τ := by
      field_simp
    _ ≤ (lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L)^2*h := by gcongr
    _ ≤ 1/324 := hbase
    _ ≤ 1/144 := by norm_num

/-- All three scalar hypotheses of the real endpoint theorem are consequences, not callbacks. -/
theorem injectivity_margins (hC : 1 ≤ Cstar) (h3 : 3*h ≤ Real.log 2)
    {τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) :
    2*Real.sqrt (64*interpolationRemainderConstant 2*coarseTrajectoryQ J b) +
      Real.sqrt ((lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*τ)^2 /
        (Real.exp τ-1)) ≤ 1/4 ∧
    lebesgueLog (J-1)*h*(2*(7584*L)) < 1 ∧
    lebesgueLog (J-1)*τ*(2*(7584*L))*
      (twoStartFactor (lebesgueLog (J-1)) h (2*(7584*L))+Real.exp h) < 1 := by
  have hk := p.frobenius_kappa_le_sixteenth
  have hk' : lebesgueLog (J-1)*h*(2*(7584*L)) ≤ 1/8 := by nlinarith
  have hhlog : h ≤ Real.log 2 := by linarith [p.step_pos]
  refine ⟨two_own_start_guard_of_one_144 (p.injectivity_own_start_budget hC)
    (p.injectivity_collision_budget hC hτ hτh), by linarith, ?_⟩
  have ht := twoStartFactor_target_margin (coarse_lebesgueLog_bounds p.nodes).1
    p.step_pos.le hhlog (by have := p.tolerance_pos; positivity : 0 ≤ 2*(7584*L)) hk'
    (show (τ:ℝ) ∈ Set.Icc 0 (0+h) by constructor <;> linarith)
  simp only [sub_zero] at ht
  exact ht.trans_lt (by norm_num)
end CoarseTrajectoryScale
end SqrtDiffusion.Parameters
