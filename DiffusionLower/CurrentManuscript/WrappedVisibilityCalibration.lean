import DiffusionLower.CurrentManuscript.WindowCalibration
import DiffusionLower.Revision20261203.PreprocessingWrappedThresholdScale

/-! Threshold-window calibration at the current score logarithm. -/
noncomputable section
open Real
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 500000

theorem current_wrapped_threshold_probability {r m L D s : ℝ}
    (hm : 0<m) (hmr : m≤r) (hL : 1≤L) (hD : 0≤D) (hs : 0<s) :
    2*(D*sqrt L+3)/(s*sqrt r)≤(2*(D+3)/s)*sqrt (L/m) := by
  have hLm : 0≤L := by linarith
  have hS : 1≤sqrt L := by rw [one_le_sqrt]; exact hL
  have hnum : D*sqrt L+3≤(D+3)*sqrt L := by nlinarith
  calc
    _ ≤ 2*((D+3)*sqrt L)/(s*sqrt r) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by positivity)
    _ ≤ 2*((D+3)*sqrt L)/(s*sqrt m) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hmr) hs.le)
    _ = _ := by rw [sqrt_div hLm]; ring

theorem current_wrapped_threshold_width {L ζ : ℝ} (hL : 0≤L) (hζ : 0<ζ) (hζ1 : ζ≤1) :
    ∃ D : ℝ, 0<D ∧ ∀ esc,0<esc → esc≤1 →
      L*exp (-(D*sqrt (currentScoreLog esc))^2/(2*(π/2)^2))≤ζ*esc := by
  obtain ⟨D,hD,h⟩ := wrapped_threshold_width_log_scale hL hζ hζ1
  refine ⟨D,hD,fun esc he he1 => ?_⟩
  have hz : 2≤exp 1/esc := by
    have h2 : (2:ℝ)<exp 1 := exp_one_gt_two
    exact (le_div_iff₀ he).2 (by nlinarith)
  have hh := h (exp 1/esc) hz
  rw [log_div (exp_ne_zero _) he.ne',log_exp] at hh
  change L*exp (-(D*sqrt (currentScoreLog esc))^2/(2*(π/2)^2))≤_ at hh
  apply hh.trans
  rw [div_div_eq_mul_div]
  have heE : ζ*esc/exp 1≤ζ*esc := div_le_self (by positivity) (one_le_exp zero_le_one)
  simpa only [mul_comm,mul_left_comm,mul_assoc] using heE

theorem current_wrapped_seven_gradient_reserve {T ζ esc t : ℝ}
    (_hT : 0<T) (he : 0≤esc) (_ht : 0≤t) (htT : t≤2*T)
    (hζ : 0≤ζ) (hBudget : 28*ζ*sqrt (2*T)≤1) :
    sqrt t*(7*(ζ*esc))≤esc/4 := by
  have hh := mul_le_mul_of_nonneg_left (sqrt_le_sqrt htT) (show 0≤28*ζ by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (hh.trans hBudget) he]

end DiffusionLower.CurrentManuscript
