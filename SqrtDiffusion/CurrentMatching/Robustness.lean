import SqrtDiffusion.CurrentMatching.Scalars
import DiffusionLower.CurrentManuscript.WindowCalibration

/-! Exact calibration and algebra in the price-of-robustness discussion.
The query and necessary-accuracy inequalities are the separate lower-theorem
inputs; no oracle or minimax lower bound is assumed as a new axiom. -/
noncomputable section
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching

def robustnessScale (C₀ : ℝ) : ℝ := (Real.sqrt (2*C₀))⁻¹

theorem robustnessScale_pos {C₀ : ℝ} (hC : 0 < C₀) : 0 < robustnessScale C₀ := by
  unfold robustnessScale
  positivity

theorem robustnessScale_sq {C₀ : ℝ} (hC : 0 < C₀) :
    robustnessScale C₀ ^ 2 = 1/(2*C₀) := by
  rw [robustnessScale,inv_pow,Real.sq_sqrt (by positivity),one_div]

/-- The two equal error contributions give the requested Hellinger square. -/
theorem robustness_accuracy_calibration {C₀ ε B : ℝ} (hC : 0 < C₀) (hB : B ≠ 0) :
    C₀*((robustnessScale C₀*ε)^2+B^2*(robustnessScale C₀*ε/B)^2) = ε^2 := by
  rw [div_pow,mul_pow,robustnessScale_sq hC]
  field_simp
  ring

theorem calibrated_accuracy_term {C₀ d ε B : ℝ} (hC : 0 < C₀) (hε : ε ≠ 0) (hB : B ≠ 0) :
    (d*(robustnessScale C₀*ε/B)^2/ε^2)*B^2 = d/(2*C₀) := by
  rw [div_pow,mul_pow,robustnessScale_sq hC]
  field_simp

/-- The accuracy-dependent query lower bound yields the printed robustness
product, with its explicit dependence on the fixed guarantee constant. -/
theorem robustness_product {C₀ c d ε B q : ℝ}
    (hC : 0 < C₀) (hε : ε ≠ 0) (hB : 0 < B)
    (hQuery : c*(d*(robustnessScale C₀*ε/B)^2/ε^2) ≤ q) :
    (c/(2*C₀))*d ≤ q*B^2 := by
  have h := mul_le_mul_of_nonneg_right hQuery (sq_nonneg B)
  rw [mul_assoc,calibrated_accuracy_term hC hε hB.ne'] at h
  convert h using 1; ring

/-- The same implication includes algorithms with infinite expected count. -/
theorem robustness_product_extended {C₀ c d ε B : ℝ} {q : ℝ≥0∞}
    (hC : 0 < C₀) (hc : 0 ≤ c) (hd : 0 ≤ d) (hε : ε ≠ 0) (hB : 0 < B)
    (hQuery : ENNReal.ofReal (c*(d*(robustnessScale C₀*ε/B)^2/ε^2)) ≤ q) :
    ENNReal.ofReal ((c/(2*C₀))*d) ≤ q*ENNReal.ofReal (B^2) := by
  calc
    _ = ENNReal.ofReal (c*(d*(robustnessScale C₀*ε/B)^2/ε^2))*ENNReal.ofReal (B^2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc,calibrated_accuracy_term hC hε hB.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hQuery (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (B^2))

/-- Necessary score tolerance gives the square-root logarithmic lower
threshold on amplification, with no query-count restriction. -/
theorem robustness_amplification_floor {C₀ c ε B L : ℝ}
    (_hC : 0 < C₀) (hε : 0 < ε) (hB : 0 < B)
    (hNecessary : c*(robustnessScale C₀*ε/B)*Real.sqrt L ≤ ε) :
    c*robustnessScale C₀*Real.sqrt L ≤ B := by
  have h := mul_le_mul_of_nonneg_right hNecessary hB.le
  have he : (c*(robustnessScale C₀*ε/B)*Real.sqrt L)*B =
      (c*robustnessScale C₀*Real.sqrt L)*ε := by field_simp
  rw [he,mul_comm ε B] at h
  exact (mul_le_mul_iff_left₀ hε).mp h

/-- A square-root budget forces fourth-root amplification. -/
theorem squareRoot_budget_amplification {C₀ c d B q K : ℝ}
    (hC : 0 < C₀) (hc : 0 ≤ c) (hd : 0 < d) (hB : 0 ≤ B) (hK : 0 < K)
    (hProduct : (c/(2*C₀))*d ≤ q*B^2) (hBudget : q ≤ K*Real.sqrt d) :
    Real.sqrt (c/(2*C₀*K))*Real.sqrt (Real.sqrt d) ≤ B := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hq := mul_le_mul_of_nonneg_right hBudget (sq_nonneg B)
  have hsq : (c/(2*C₀*K))*Real.sqrt d ≤ B^2 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hK hs)).mp
    have he : ((c/(2*C₀*K))*Real.sqrt d)*(K*Real.sqrt d) = (c/(2*C₀))*d := by
      rw [show ((c/(2*C₀*K))*Real.sqrt d)*(K*Real.sqrt d) =
        (c/(2*C₀))*((Real.sqrt d)^2) by field_simp]
      rw [Real.sq_sqrt hd.le]
    rw [he]
    exact hProduct.trans (by nlinarith only [hq])
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hB] at h
  exact h

theorem calibrated_scoreLog {C₀ ε B : ℝ} (hC : 0 < C₀) (hε : 0 < ε) (hB : 0 < B) :
    DiffusionLower.CurrentManuscript.currentScoreLog (robustnessScale C₀*ε/B) =
      Real.log (Real.exp 1*B/(robustnessScale C₀*ε)) := by
  have hs := robustnessScale_pos hC
  rw [DiffusionLower.CurrentManuscript.currentScoreLog,
    Real.log_div (mul_ne_zero hs.ne' hε.ne') hB.ne',
    Real.log_div (mul_ne_zero (Real.exp_pos _).ne' hB.ne') (mul_ne_zero hs.ne' hε.ne'),
    Real.log_mul (Real.exp_pos _).ne' hB.ne',Real.log_exp]
  ring

/-- Dimension bounded by a fixed logarithmic power admits every finite
positive B in the expanded matching range. -/
theorem robustness_matching_range_of_dimension {d L A C₀ ε B : ℝ}
    (hDimension : d ≤ L^A) :
    min d (Real.log (Real.exp 1*B/(robustnessScale C₀*ε))) ≤ L^A :=
  (min_le_left _ _).trans hDimension

end SqrtDiffusion.CurrentMatching
