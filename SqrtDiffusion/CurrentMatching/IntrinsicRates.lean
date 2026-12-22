import SqrtDiffusion.CurrentMatching.IntrinsicDense
import SqrtDiffusion.CurrentMatching.MinimaxLower
import SqrtDiffusion.CurrentMatching.Scalars

/-! Current three-term intrinsic query lower bound in the presently proved
dense accuracy range. This does not remove its exponential accuracy gate. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy

theorem intrinsic_queryComplexity_above_exponential :
    ∃ d₀ : ℕ, ∃ c c₀ : ℝ, 2 ≤ d₀ ∧ 0 < c ∧ 0 < c₀ ∧
      ∀ (d : ℕ) (D δ esc ε : ℝ), (d₀:ℝ) ≤ D → D ≤ d →
        0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 → Real.exp (-c₀*D) < ε → ε ≤ 1/10 →
        ENNReal.ofReal (c*max 1 (max (Real.sqrt (D/currentScoreLog esc)) (D*esc^2/ε^2))) ≤
          queryComplexity ε (allTimeScoreClass d D δ esc) := by
  obtain ⟨r,cw,hr,hcw,hw⟩ := intrinsic_queryComplexity_window
  obtain ⟨s,cd,c₀,hs,hcd,hc₀,hdense⟩ := intrinsic_queryComplexity_dense_above_exponential
  let d₀ := max r s
  let c := min (1/4) (min cw cd)
  have hc : 0 < c := lt_min (by norm_num) (lt_min hcw hcd)
  refine ⟨d₀,c,c₀,hr.trans (le_max_left _ _),hc,hc₀,?_⟩
  intro d D δ esc ε hD hDd hδ hδ1 he he1 hε hε1
  have hrD : (r:ℝ) ≤ D := (Nat.cast_le.mpr (le_max_left r s)).trans hD
  have hsD : (s:ℝ) ≤ D := (Nat.cast_le.mpr (le_max_right r s)).trans hD
  have hD2 : (2:ℝ) ≤ D := (Nat.cast_le.mpr hr).trans hrD
  have hdpR : (0:ℝ) < d := lt_of_lt_of_le (by linarith : (0:ℝ) < D) hDd
  have hdp : 0 < d := by exact_mod_cast hdpR
  have hε0 : 0 < ε := (Real.exp_pos _).trans hε
  let S := allTimeScoreClass d D δ esc
  have hOne : ENNReal.ofReal (1/4) ≤ queryComplexity ε S := by
    apply queryComplexity_constant hdp (by linarith) hδ hδ1 he.le le_rfl hε0.le
      (hε1.trans (by norm_num : (1:ℝ)/10 ≤ 1/8)) S
    exact allTimeBothScoresClass_subset d D δ esc 1
  have hWindow := hw d D δ esc ε hrD hDd hδ hδ1 he he1 hε0.le (hε1.trans (by norm_num))
  have hDense := hdense d D δ esc ε hsD hDd hδ hδ1 he.le hε hε1
  apply SqrtDiffusion.CurrentMatching.general_query_lower_extended _ _ _ hc.le
  · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hOne
  · apply (ENNReal.ofReal_le_ofReal ?_).trans hWindow
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (Real.sqrt_nonneg _)
  · apply (ENNReal.ofReal_le_ofReal ?_).trans hDense
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)

end DiffusionLower.CurrentManuscript.PublicPolicy
