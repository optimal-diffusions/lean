import SqrtDiffusion.CurrentMatching.PrivateMinimaxLower
import SqrtDiffusion.CurrentMatching.SupportedWindowPhysical
import SqrtDiffusion.CurrentMatching.SupportedDenseRange

/-! Literal public minimax lower bounds on the support-restricted hard class. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open RevisedPadding

theorem supported_queryComplexity_window :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 1 ≤ d₀ ∧ 0 < c ∧ 1 ≤ C ∧
      ∀ (d : ℕ) (δ esc ε : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
        0 ≤ ε → ε ≤ 49/100 → ∀ S : Set (Input d d δ esc),
        (allTimePointwiseBothScoresClass d d δ esc C ∩ {I | fitsBall I}) ⊆ S →
        ENNReal.ofReal (c*Real.sqrt ((d:ℝ)/currentScoreLog esc)) ≤ queryComplexity ε S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,h⟩ := supported_critical_window_query_allTime
  refine ⟨d₀,c,C,hd₀,hc,hC,?_⟩
  intro d δ esc ε hd hδ hδ1 he he1 hε hε1 S hClass
  apply queryComplexity_lower_of_private hε S
  intro A hterm hacc
  apply h d δ esc hd hδ hδ1 he he1 _ A _ S hClass hterm
  apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 49/100)
  intro I
  have hs := Real.sqrt_le_sqrt ((positive_squaredHellinger_le_on A _ S I).trans hacc)
  rw [Real.sqrt_sq hε] at hs
  exact (totalVariationDistance_le_sqrt_squaredHellinger _ _).trans (hs.trans hε1)

theorem supported_queryComplexity_dense_above_exponential :
    ∃ d₀ : ℕ, ∃ c c₀ C : ℝ, 4 ≤ d₀ ∧ 0 < c ∧ 0 < c₀ ∧ 4 ≤ C ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (esc ε : ℝ), 0 ≤ esc →
        Real.exp (-c₀*d) < ε → ε ≤ 1/10 → ∀ S : Set (Input d d 1 esc),
        (allTimeBothScoresClass d d 1 esc C ∩ {I | fitsBall I}) ⊆ S →
        ENNReal.ofReal (c*((d:ℝ)*esc^2/ε^2)) ≤ queryComplexity ε S := by
  obtain ⟨d₀,c,c₀,C,hd₀,hc,hc₀,hC,h⟩ := supported_dense_unit_query_above_exponential
  refine ⟨d₀,c,c₀,C,hd₀,hc,hc₀,hC,?_⟩
  intro d hd esc ε he hε hε1 S hClass
  apply queryComplexity_lower_of_private ((Real.exp_pos _).trans hε).le S
  intro A hterm hacc
  exact h d hd esc ε he hε hε1 _ A _ S hClass hterm hacc

end DiffusionLower.CurrentManuscript.PublicPolicy
