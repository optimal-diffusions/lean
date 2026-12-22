import SqrtDiffusion.CurrentMatching.IntrinsicWindow
import SqrtDiffusion.CurrentMatching.SupportedDensePhysical

/-! The current dense rate at real intrinsic dimension, in its proved
above-exponential accuracy range. The remaining tiny-accuracy case belongs
to the separate capped-log necessary-accuracy argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open RevisedPadding

theorem intrinsic_queryComplexity_dense_above_exponential :
    ∃ d₀ : ℕ, ∃ c c₀ : ℝ, 2 ≤ d₀ ∧ 0 < c ∧ 0 < c₀ ∧
      ∀ (d : ℕ) (D δ esc ε : ℝ), (d₀:ℝ) ≤ D → D ≤ d →
        0 < δ → δ ≤ 1 → 0 ≤ esc → Real.exp (-c₀*D) < ε → ε ≤ 1/10 →
        ENNReal.ofReal (c*(D*esc^2/ε^2)) ≤ queryComplexity ε (allTimeScoreClass d D δ esc) := by
  obtain ⟨r,c,c₀,C,hr,hc,hc₀,_hC,h⟩ := supported_dense_physical_query_above_exponential
  let d₀ := 2*max 2 r
  have hd₀ : 2 ≤ d₀ := by dsimp [d₀]; omega
  refine ⟨d₀,c/2,c₀/2,hd₀,by positivity,by positivity,?_⟩
  intro d D δ esc ε hD hDd hδ hδ1 he heps heps1
  let m := ⌊D⌋₊
  have hd₀R : (2:ℝ) ≤ d₀ := by exact_mod_cast hd₀
  have hD2 : 2 ≤ D := hd₀R.trans hD
  have hrD : (r:ℝ) ≤ D := by
    have hh : r ≤ d₀ := by dsimp [d₀]; omega
    have hhR : (r:ℝ) ≤ d₀ := by exact_mod_cast hh
    exact hhR.trans hD
  have hrm : r ≤ m := Nat.le_floor hrD
  have hm0 : 0 < m := by omega
  have hmD : (m:ℝ) ≤ D := Nat.floor_le (by linarith)
  have hmd : m ≤ d := Nat.cast_le.mp (hmD.trans hDd)
  have hD1 : 1 ≤ D := by linarith
  have hF : D ≤ 2*(m:ℝ) := by
    have hi := Nat.lt_floor_add_one D
    dsimp only [m]
    linarith
  have hepsm : Real.exp (-c₀*(m:ℝ)) < ε := by
    apply lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) heps
    nlinarith
  let S := allTimeScoreClass d D δ esc
  let T := pullbackClass hmd hm0 hδ hδ1 hD1 hmD S
  have hClass : (allTimeBothScoresClass m m δ esc C ∩ {I | fitsBall I}) ⊆ T := by
    intro I hI
    exact ⟨hI.2,paddedInput_allTimeScoreError hmd hm0 hδ hδ1 hD1 hmD I hI.2 hI.1.1⟩
  have hlocal : ENNReal.ofReal (c*((m:ℝ)*esc^2/ε^2)) ≤ queryComplexity ε T := by
    apply queryComplexity_lower_of_private ((Real.exp_pos _).trans hepsm).le T
    intro A hterm hacc
    exact h m δ esc ε hrm hδ hδ1 he hepsm heps1 _ A _ T hClass hterm hacc
  have hscale : (c/2)*(D*esc^2/ε^2) ≤ c*((m:ℝ)*esc^2/ε^2) := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ c/2))
      (div_nonneg (sq_nonneg esc) (sq_nonneg ε))
    convert hh using 1 <;> ring
  exact (ENNReal.ofReal_le_ofReal hscale).trans
    (hlocal.trans (queryComplexity_padding_le hmd hm0 hδ hδ1 hD1 hmD S))

end DiffusionLower.CurrentManuscript.PublicPolicy
