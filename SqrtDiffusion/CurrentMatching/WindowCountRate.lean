import SqrtDiffusion.CurrentMatching.WindowCappedLedger
import SqrtDiffusion.CurrentMatching.WindowPreprocessingScalars

/-! The literal max-one window count and absolute failure constants. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.CurrentManuscript DiffusionLower.Cloud.Revised

def windowCoefficient : ℝ := 1+2/log 2

theorem windowCoefficient_ge_one : 1≤windowCoefficient := by
  have hlog : 0<log 2 := log_pos (by norm_num)
  unfold windowCoefficient
  linarith [div_nonneg (by norm_num : (0:ℝ)≤2) hlog.le]

theorem cappedWindowRate_pos {d : ℕ} (hd : 1≤d) {esc κ : ℝ}
    (he : 0<esc) (he1 : esc≤1) : 0<cappedWindowRate d esc κ := by
  have hw := (current_window_reserves hd he he1).2.1
  have hN : (0:ℝ)<currentSizeCount d κ := by exact_mod_cast currentSizeCount_pos d κ
  have hC : 0<windowCoefficient := lt_of_lt_of_le zero_lt_one windowCoefficient_ge_one
  exact lt_min zero_lt_one (div_pos (mul_pos hC hw) hN)

theorem rate_mul_windowCount_le {d : ℕ} (hd : 1≤d) {esc κ : ℝ}
    (he : 0<esc) (he1 : esc≤1) :
    cappedWindowRate d esc κ*criticalWindowCount d esc κ≤windowCoefficient := by
  have hw := (current_window_reserves hd he he1).2.1
  have hN : (0:ℝ)<currentSizeCount d κ := by exact_mod_cast currentSizeCount_pos d κ
  by_cases h : (currentSizeCount d κ:ℝ)/currentWindowWidth d esc≤1
  · rw [criticalWindowCount,max_eq_left h,mul_one]
    exact (min_le_left _ _).trans windowCoefficient_ge_one
  · rw [criticalWindowCount,max_eq_right (le_of_not_ge h)]
    calc
      _≤(((1+2/log 2)*currentWindowWidth d esc)/(currentSizeCount d κ:ℝ))*
          ((currentSizeCount d κ:ℝ)/currentWindowWidth d esc) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _=windowCoefficient := by unfold windowCoefficient; field_simp

theorem windowCount_inverse_rate {d : ℕ} (hd : 1≤d) {esc κ x : ℝ}
    (he : 0<esc) (he1 : esc≤1) (hx : 0≤x) :
    criticalWindowCount d esc κ/windowCoefficient*x≤x/cappedWindowRate d esc κ := by
  have hC : 0<windowCoefficient := lt_of_lt_of_le zero_lt_one windowCoefficient_ge_one
  apply (le_div_iff₀ (cappedWindowRate_pos hd he he1)).2
  calc
    _=(cappedWindowRate d esc κ*criticalWindowCount d esc κ)*(x/windowCoefficient) := by ring
    _≤windowCoefficient*(x/windowCoefficient) :=
      mul_le_mul_of_nonneg_right (rate_mul_windowCount_le hd he he1) (div_nonneg hx hC.le)
    _=x := by field_simp

def windowSizeRate : ℝ := falseHitRate/2

def windowFailureRate : ℝ := min recognitionMissRate (falseHitRate-windowSizeRate)

theorem windowSizeRate_pos : 0<windowSizeRate := half_pos falseHitRate_pos

theorem windowFailureRate_pos : 0<windowFailureRate := by
  have hs : sqrt (2:ℝ)<sqrt 3 := sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm : 0<recognitionMissRate := div_pos (sq_pos_of_pos (sub_pos.mpr hs)) (by norm_num)
  exact lt_min hm (by unfold windowSizeRate; linarith [falseHitRate_pos])

theorem window_failure_envelope {d : ℕ} {b : ℝ} (_hb : 0≤b) (hb1 : b≤1) :
    exp (-recognitionMissRate*d)*b+2*exp (-(falseHitRate-windowSizeRate)*d)≤
      3*exp (-windowFailureRate*d) := by
  have hd0 := Nat.cast_nonneg (α:=ℝ) d
  have hm : exp (-recognitionMissRate*d)≤exp (-windowFailureRate*d) :=
    exp_le_exp.mpr (by unfold windowFailureRate; nlinarith [min_le_left recognitionMissRate (falseHitRate-windowSizeRate)])
  have hh : exp (-(falseHitRate-windowSizeRate)*d)≤exp (-windowFailureRate*d) :=
    exp_le_exp.mpr (by unfold windowFailureRate; nlinarith [min_le_right recognitionMissRate (falseHitRate-windowSizeRate)])
  nlinarith [mul_le_mul_of_nonneg_left hb1 (exp_nonneg (-recognitionMissRate*d))]

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
