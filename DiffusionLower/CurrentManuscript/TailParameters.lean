import DiffusionLower.CurrentManuscript.TailInputPair
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The exact maximal tail endpoint and its current logarithmic span. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace DiffusionLower.CurrentManuscript

def currentTailRadius (d β : ℝ) : ℝ := Real.sqrt (d/(4*β))
def currentTailSpan (d δ β : ℝ) : ℝ := Real.log (currentTailRadius d β/(Real.sqrt δ/4))

theorem currentTailSpan_eq {d δ β : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hβ : 0 < β) :
    currentTailSpan d δ β=(1/2)*Real.log (d/δ)+Real.log 2-(1/2)*Real.log β := by
  have hR : 0 < currentTailRadius d β := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 < Real.sqrt δ/4 := by positivity
  have h4 : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
    norm_num
  unfold currentTailSpan
  rw [Real.log_div hR.ne' ha.ne',currentTailRadius,Real.log_sqrt (by positivity),
    Real.log_div hd.ne' (by positivity : 4*β ≠ 0),Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hβ.ne',
    Real.log_div (Real.sqrt_pos.mpr hδ).ne' (by norm_num),Real.log_sqrt hδ.le,
    Real.log_div hd.ne' hδ.ne',h4]
  ring

theorem currentTailSpan_gates {d δ β : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hβ : 0 < β) (hβsmall : β ≤ Real.exp (-64)) :
    Real.sqrt δ/4 < currentTailRadius d β ∧ 1 ≤ currentTailSpan d δ β ∧
      -Real.log β ≤ 2*currentTailSpan d δ β ∧ β ≤ 1/4 := by
  have hd0 : 0 < d := by linarith
  have hD : 0 ≤ Real.log (d/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have h2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hu : 64 ≤ -Real.log β := by
    have hh := Real.log_le_log hβ hβsmall
    rw [Real.log_exp] at hh
    linarith
  have hJ : 32 ≤ currentTailSpan d δ β := by rw [currentTailSpan_eq hd0 hδ hβ]; linarith
  have ha : 0 < Real.sqrt δ/4 := by positivity
  have hR : 0 < currentTailRadius d β := Real.sqrt_pos.mpr (by positivity)
  have haR : Real.sqrt δ/4 < currentTailRadius d β := by
    have hh : Real.log (Real.sqrt δ/4) < Real.log (currentTailRadius d β) := by
      unfold currentTailSpan at hJ
      rw [Real.log_div hR.ne' ha.ne'] at hJ
      linarith
    exact (Real.log_lt_log_iff ha hR).mp hh
  refine ⟨haR,by linarith,?_,?_⟩
  · rw [currentTailSpan_eq hd0 hδ hβ]
    linarith
  · have he : Real.exp (-64) ≤ 1/4 := by
      rw [Real.exp_neg,one_div]
      exact (inv_le_inv₀ (Real.exp_pos 64) (by norm_num : (0:ℝ)<4)).mpr
        (by linarith [Real.add_one_le_exp 64])
    exact hβsmall.trans he

end DiffusionLower.CurrentManuscript
