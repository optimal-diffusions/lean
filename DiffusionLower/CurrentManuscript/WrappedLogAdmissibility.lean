import DiffusionLower.CurrentManuscript.WindowCalibration
import DiffusionLower.Revision20261203.PreprocessingWrappedGlobalVisibilityBudget

/-! The older analytic admissibility gate follows from the current logarithm on the informative branch. -/
noncomputable section
open Real Filter
open scoped Topology
namespace DiffusionLower.CurrentManuscript

theorem current_wrapped_log_bridge {d m esc β : ℝ} (hd : 0<d) (he : 0<esc)
    (hD : log d≤β*m/64) (hL : currentScoreLog esc≤β*m/64) :
    log (d/esc)≤β*m/32 := by
  rw [log_div hd.ne' he.ne']
  dsimp [currentScoreLog] at hL
  linarith

theorem current_wrapped_log_dimension_eventual {c : ℝ} (hc : 0<c) :
    ∀ᶠ d : ℕ in atTop, log (d:ℝ)≤c*d := by
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (isLittleO_log_id_atTop.bound hc)
  filter_upwards [hh] with d hd
  have h := (le_abs_self (log (d:ℝ))).trans hd
  simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(d:ℝ) by positivity),id_eq] using h

theorem current_wrapped_log_admissibility {α β : ℝ} (hα : 0<α) (hβ : 0<β) :
    ∀ᶠ d : ℕ in atTop, ∀m esc : ℝ,
      α*(d:ℝ)/128≤m → 0<esc → currentScoreLog esc≤(β*α/8192)*d →
      log ((d:ℝ)/esc)≤β*m/32 := by
  filter_upwards [current_wrapped_log_dimension_eventual (show 0<β*α/8192 by positivity),
    eventually_ge_atTop (1:ℕ)] with d hd hd1 m esc hm he hL
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.2 (by omega)
  have hM := mul_le_mul_of_nonneg_left hm hβ.le
  have hCap : (β*α/8192)*(d:ℝ)≤β*m/64 := by nlinarith
  exact current_wrapped_log_bridge hd0 he (hd.trans hCap) (hL.trans hCap)

end DiffusionLower.CurrentManuscript
