import DiffusionLower.CurrentManuscript.TailNecessityGeneric

/-! Scalar choices for the current necessary-accuracy endpoint, with absolute constants fixed first. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace DiffusionLower.CurrentManuscript

def currentTailSmallWeight : ℝ := Real.exp (-64)
def currentTailAccuracyThreshold : ℝ := currentTailSmallWeight/64

theorem currentTailSmallWeight_pos : 0 < currentTailSmallWeight := Real.exp_pos _
theorem currentTailSmallWeight_le_one : currentTailSmallWeight ≤ 1 :=
  Real.exp_le_one_iff.mpr (by norm_num)
theorem currentTailAccuracyThreshold_pos : 0 < currentTailAccuracyThreshold := by
  unfold currentTailAccuracyThreshold
  exact div_pos currentTailSmallWeight_pos (by norm_num)

theorem log_physical_tv_scale {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    Real.log (Real.exp 1*d/δ)=1+Real.log (d/δ) := by
  rw [mul_div_assoc,Real.log_mul (Real.exp_pos _).ne' (div_pos hd hδ).ne',Real.log_exp]

theorem small_hellinger_tail_parameters {d δ ε : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold) :
    let β := 4096*ε^2
    0 < β ∧ β ≤ currentTailSmallWeight ∧
      0 < Real.log (d/(δ*ε)) ∧ Real.log (d/(δ*ε))/4 ≤ currentTailSpan d δ β := by
  let β := 4096*ε^2
  have hb : 0 < currentTailSmallWeight := currentTailSmallWeight_pos
  have hεb : ε ≤ currentTailSmallWeight := by
    dsimp [currentTailAccuracyThreshold] at hεsmall
    linarith
  have hu : 64 ≤ -Real.log ε := by
    have hh := Real.log_le_log hε hεb
    rw [currentTailSmallWeight,Real.log_exp] at hh
    linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβb : β ≤ currentTailSmallWeight := by
    have h0 : 0 ≤ 64*ε := by positivity
    have h1 : 64*ε ≤ currentTailSmallWeight := by
      simpa only [mul_comm] using (le_div_iff₀ (by norm_num : (0:ℝ)<64)).mp hεsmall
    have hh := pow_le_pow_left₀ h0 h1 2
    have hb2 : currentTailSmallWeight^2 ≤ currentTailSmallWeight := by
      simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left currentTailSmallWeight_le_one
        currentTailSmallWeight_pos.le
    dsimp [β]
    nlinarith [hh,hb2]
  have hd0 : 0 < d := by linarith
  have hD : 0 ≤ Real.log (d/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hL : Real.log (d/(δ*ε))=Real.log (d/δ)-Real.log ε := by
    rw [show d/(δ*ε)=(d/δ)/ε by ring,Real.log_div (div_pos hd0 hδ).ne' hε.ne']
  have hlogβ : Real.log β=12*Real.log 2+2*Real.log ε := by
    dsimp [β]
    rw [Real.log_mul (by norm_num : (4096:ℝ) ≠ 0) (sq_pos_of_pos hε).ne',Real.log_pow,
      show (4096:ℝ)=(2:ℝ)^12 by norm_num,Real.log_pow]
    norm_num
  have h2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh
  refine ⟨hβ,hβb,?_,?_⟩
  · rw [hL]
    linarith
  · rw [currentTailSpan_eq hd0 hδ hβ,hlogβ,hL]
    linarith

theorem small_tv_tail_parameters {d δ ε : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold) :
    let β := currentTailSmallWeight
    let h := 32*ε/β
    0 ≤ h ∧ h ≤ 1 ∧ 16*ε < h*β ∧
      0 < Real.log (Real.exp 1*d/δ) ∧
      Real.log (Real.exp 1*d/δ)/2 ≤ currentTailSpan d δ β := by
  let β := currentTailSmallWeight
  let h := 32*ε/β
  have hb : 0 < β := currentTailSmallWeight_pos
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hh1 : h ≤ 1 := by
    apply (div_le_one hb).mpr
    dsimp [currentTailAccuracyThreshold] at hεsmall
    linarith
  have heq : h*β=32*ε := by dsimp [h]; field_simp
  have hd0 : 0 < d := by linarith
  have hD : 0 ≤ Real.log (d/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hlogβ : Real.log β=(-64:ℝ) := Real.log_exp _
  have h2 : 0 ≤ Real.log (2:ℝ) := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  refine ⟨hh,hh1,?_,?_,?_⟩
  · rw [heq]
    linarith
  · rw [log_physical_tv_scale hd0 hδ]
    linarith
  · rw [currentTailSpan_eq hd0 hδ hb,hlogβ,log_physical_tv_scale hd0 hδ]
    linarith

end DiffusionLower.CurrentManuscript
