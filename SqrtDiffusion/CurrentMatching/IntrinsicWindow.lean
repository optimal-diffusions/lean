import SqrtDiffusion.CurrentMatching.IntrinsicPublicPadding
import SqrtDiffusion.CurrentMatching.IntrinsicPromises
import SqrtDiffusion.CurrentMatching.SupportedMinimax

/-! The sharpened current window rate at real supplied intrinsic dimension.
The local dimension is literally floor D and its actual ball-supported
witnesses are embedded with zero signal in all remaining coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open RevisedPadding

theorem floor_current_window {D L : ℝ} (hD : 2 ≤ D) (hL : 0 ≤ L) :
    Real.sqrt (D/L) ≤ 2*Real.sqrt ((⌊D⌋₊:ℝ)/L) := by
  have hi := Nat.lt_floor_add_one D
  have hF : D ≤ 2*(⌊D⌋₊:ℝ) := by linarith
  have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hF hL)
  rw [mul_div_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).2 (by norm_num)) (Real.sqrt_nonneg _))

theorem intrinsic_queryComplexity_window :
    ∃ d₀ : ℕ, ∃ c : ℝ, 2 ≤ d₀ ∧ 0 < c ∧
      ∀ (d : ℕ) (D δ esc ε : ℝ), (d₀:ℝ) ≤ D → D ≤ d →
        0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 → 0 ≤ ε → ε ≤ 49/100 →
        ENNReal.ofReal (c*Real.sqrt (D/currentScoreLog esc)) ≤
          queryComplexity ε (allTimeScoreClass d D δ esc) := by
  obtain ⟨r,c,C,hr,hc,_hC,h⟩ := supported_queryComplexity_window
  let d₀ := 2*max 2 r
  have hd₀ : 2 ≤ d₀ := by dsimp [d₀]; omega
  refine ⟨d₀,c/2,hd₀,by positivity,?_⟩
  intro d D δ esc ε hD hDd hδ hδ1 he he1 hε hε1
  let m := ⌊D⌋₊
  have hd₀R : (2:ℝ) ≤ d₀ := by exact_mod_cast hd₀
  have hD2 : 2 ≤ D := hd₀R.trans hD
  have hrD : (r:ℝ) ≤ D := by
    have : r ≤ d₀ := by dsimp [d₀]; omega
    have hh : (r:ℝ) ≤ d₀ := by exact_mod_cast this
    exact hh.trans hD
  have hrm : r ≤ m := Nat.le_floor hrD
  have hm0 : 0 < m := by omega
  have hmD : (m:ℝ) ≤ D := Nat.floor_le (by linarith)
  have hmd : m ≤ d := Nat.cast_le.mp (hmD.trans hDd)
  have hD1 : 1 ≤ D := by linarith
  let S := allTimeScoreClass d D δ esc
  let T := pullbackClass hmd hm0 hδ hδ1 hD1 hmD S
  have hClass : (allTimePointwiseBothScoresClass m m δ esc C ∩ {I | fitsBall I}) ⊆ T := by
    intro I hI
    exact ⟨hI.2,paddedInput_allTimeScoreError hmd hm0 hδ hδ1 hD1 hmD I hI.2 hI.1.2.1⟩
  have hlocal := h m δ esc ε hrm hδ hδ1 he he1 hε hε1 T hClass
  have hL : 0 ≤ currentScoreLog esc := by
    unfold currentScoreLog
    have hlog : Real.log esc ≤ 0 := Real.log_nonpos he.le he1
    linarith
  have hscale : (c/2)*Real.sqrt (D/currentScoreLog esc) ≤
      c*Real.sqrt ((m:ℝ)/currentScoreLog esc) := by
    have hh := mul_le_mul_of_nonneg_left (floor_current_window hD2 hL) (by positivity : 0 ≤ c/2)
    nlinarith
  exact (ENNReal.ofReal_le_ofReal hscale).trans
    (hlocal.trans (queryComplexity_padding_le hmd hm0 hδ hδ1 hD1 hmD S))

end DiffusionLower.CurrentManuscript.PublicPolicy
