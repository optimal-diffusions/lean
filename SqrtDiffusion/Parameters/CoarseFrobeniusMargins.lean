import SqrtDiffusion.Parameters.CoarseTrajectoryFieldBudget
import SqrtDiffusion.Predictor.ActualPicardFrobeniusLog

/-! # The existing source calibration discharges the pointwise Frobenius margins

No constants are changed. N=J-1 retains the two-node endpoint N=1. -/
noncomputable section
namespace SqrtDiffusion.Parameters
open Predictor

theorem coarse_lebesgueLog_bounds {J : ℕ} (hJ : 2≤J) :
    1≤lebesgueLog (J-1) ∧ lebesgueLog (J-1)≤3*(J:ℝ) := by
  have hn : 1≤((J-1:ℕ):ℝ) := by exact_mod_cast (show 1≤J-1 by omega)
  have hj : (2:ℝ)≤J := by exact_mod_cast hJ
  have hid : ((J-1:ℕ):ℝ)+1=(J:ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (show 1≤J by omega))
  refine ⟨one_le_lebesgueLog _, ?_⟩
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hn)
  unfold lebesgueLog
  linarith

namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ}
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem frobenius_b_large : 100000000≤b := by
  have hc := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.2.2.1
  have hj := p.J_cube
  nlinarith

theorem frobenius_step_le_half : h≤1/2 := by
  have hb : (2:ℝ)≤b := p.J_real.trans p.J_le_b
  have hb5 : (4:ℝ)≤b^5 := calc
    _ ≤ (2:ℝ)^5 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hb 5
  have hsq := p.step_square_plain.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hb5)
  nlinarith

theorem frobenius_kappa_le_sixteenth : lebesgueLog (J-1)*h*(7584*L)≤1/16 := by
  have hlam := (coarse_lebesgueLog_bounds p.nodes).2
  have hlamb : lebesgueLog (J-1)≤3*b :=
    hlam.trans (mul_le_mul_of_nonneg_left p.J_le_b (by norm_num))
  have hb := p.frobenius_b_large
  have hb4 : b^2≤b^4 := pow_le_pow_right₀ p.large.le (by norm_num)
  have hid : lebesgueLog (J-1)*h*(7584*L)=(7584*lebesgueLog (J-1))/b^4 := by
    calc _ = (7584*lebesgueLog (J-1))*(h*L) := by ring
         _ = _ := by rw [p.product]; ring
  rw [hid]
  apply (div_le_iff₀ (pow_pos p.b_pos 4)).2
  nlinarith

theorem frobenius_h_covariance_le_kappa : h*(7584*L)≤lebesgueLog (J-1)*h*(7584*L) := by
  have ht : 0≤h*(7584*L) := mul_nonneg p.step_pos.le (mul_nonneg (by norm_num) p.tolerance_pos.le)
  nlinarith [(coarse_lebesgueLog_bounds p.nodes).1]

/-- The sufficient 41/192 is internal arithmetic, not a new source calibration. -/
theorem frobenius_simple_margin :
    lebesgueLog (J-1)*h*(7584*L)*(3+8/3*h*(7584*L)+4*(lebesgueLog (J-1)*h*(7584*L)))≤41/192 := by
  have hk := p.frobenius_kappa_le_sixteenth
  have ht := p.frobenius_h_covariance_le_kappa.trans hk
  have hk0 : 0≤lebesgueLog (J-1)*h*(7584*L) :=
    mul_nonneg (mul_nonneg (lebesgueLog_nonneg _) p.step_pos.le) (mul_nonneg (by norm_num) p.tolerance_pos.le)
  have hs : 3+8/3*h*(7584*L)+4*(lebesgueLog (J-1)*h*(7584*L))≤41/12 := by linarith
  have hm := mul_le_mul_of_nonneg_left hs hk0
  nlinarith

/-- Both hypotheses of Mathy's unchanged finite-horizon supplier are outputs. -/
theorem frobenius_margins :
    h≤1/2 ∧ lebesgueLog (J-1)*h*(7584*L)≤1/4 ∧
    lebesgueLog (J-1)*h*(7584*L)*(3+8/3*h*(7584*L)+4*(lebesgueLog (J-1)*h*(7584*L)))≤1/2 :=
  ⟨p.frobenius_step_le_half,p.frobenius_kappa_le_sixteenth.trans (by norm_num),
    p.frobenius_simple_margin.trans (by norm_num)⟩
end CoarseTrajectoryScale
end SqrtDiffusion.Parameters
