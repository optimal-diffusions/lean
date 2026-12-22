import SqrtDiffusion.CurrentMatching.IntrinsicRates
import DiffusionLower.CurrentManuscript.TailIntrinsicWholeField

/-! The real-intrinsic-dimension query theorem throughout its absolute small-accuracy range. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy

 theorem intrinsic_queryComplexity_dense_all_accuracy :
    ∃ d₀ : ℕ, ∃ c : ℝ, 512 ≤ d₀ ∧ 0 < c ∧
      ∀ (d : ℕ) (D δ esc ε : ℝ), (d₀:ℝ) ≤ D → D ≤ d →
        0 < δ → δ ≤ 1 → 0 ≤ esc → 0 < ε → ε ≤ currentTailAccuracyThreshold →
        ENNReal.ofReal (c*(D*esc^2/ε^2)) ≤ queryComplexity ε (allTimeScoreClass d D δ esc) := by
  obtain ⟨r,c,c₀,hr,hc,hc₀,hlarge⟩ := intrinsic_queryComplexity_dense_above_exponential
  let d₀ := max r 512
  let a := min c₀ 1
  have ha : 0 < a := lt_min hc₀ (by norm_num)
  have ha₀ : a ≤ c₀ := min_le_left _ _
  have ha1 : a ≤ 1 := min_le_right _ _
  let c' := min c (a/2000000)
  refine ⟨d₀,c',le_max_right _ _,lt_min hc (by positivity),?_⟩
  intro d D δ esc ε hD hDd hδ hδ' he hε hεsmall
  have hrD : (r:ℝ) ≤ D := (Nat.cast_le.mpr (le_max_left r 512)).trans hD
  have hD512 : 512 ≤ D := (Nat.cast_le.mpr (le_max_right r 512)).trans hD
  have hD0 : 0 < D := by linarith
  have hdR : (1:ℝ) ≤ d := by linarith
  have hd : 1 ≤ d := by exact_mod_cast hdR
  have hε' : ε ≤ 1/10 := by
    dsimp [currentTailAccuracyThreshold] at hεsmall
    linarith [currentTailSmallWeight_le_one]
  let S := allTimeScoreClass d D δ esc
  by_cases hs : Real.exp (-a*D) < ε
  · have hexp : Real.exp (-c₀*D) ≤ Real.exp (-a*D) := Real.exp_le_exp.mpr (by nlinarith)
    have hb := hlarge d D δ esc ε hrD hDd hδ hδ' he (hexp.trans_lt hs) hε'
    apply (ENNReal.ofReal_le_ofReal _).trans hb
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  · apply queryComplexity_lower_of_private hε.le S
    intro A hterm hacc
    have hClass : allTimeIntrinsicSpatialClass d D δ esc 258 ⊆ S := fun _ hI => hI.1
    have hb := necessary_intrinsic_algorithm_hellinger hd hδ hδ' hD512 hε hεsmall
      A SqrtDiffusion.CurrentMatching.KernelCompiler.tapeLaw S hClass hacc
    have hOne : ENNReal.ofReal (1/4) ≤ positiveCountOn A SqrtDiffusion.CurrentMatching.KernelCompiler.tapeLaw S := by
      apply CurrentManuscript.constant_query_hellinger (by omega) (by linarith : 1 ≤ D) hδ hδ' he
        (by norm_num : (1:ℝ) ≤ 1) A _ S (allTimeBothScoresClass_subset d D δ esc 1) hterm
      have hsquare : ε^2 ≤ 1/100 := by nlinarith
      exact hacc.trans (by linarith)
    have hL : a*D ≤ Real.log ((d:ℝ)/(δ*ε)) := by
      rw [show (d:ℝ)/(δ*ε)=((d:ℝ)/δ)/ε by ring,
        Real.log_div (by positivity : (d:ℝ)/δ ≠ 0) hε.ne']
      have hlogε := Real.log_le_log hε (le_of_not_gt hs)
      rw [Real.log_exp] at hlogε
      have hlogD : 0 ≤ Real.log ((d:ℝ)/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
      linarith
    have hMin : a*D ≤ min D (Real.log ((d:ℝ)/(δ*ε))) := le_min (by nlinarith) hL
    have hsmall : a*(D*esc^2/ε^2) ≤ 327680 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos hε)).mpr
      have hh := mul_le_mul_of_nonneg_left hMin (sq_nonneg esc)
      nlinarith
    apply (ENNReal.ofReal_le_ofReal _).trans hOne
    calc
      _ ≤ (a/2000000)*(D*esc^2/ε^2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ 1/4 := by nlinarith

 theorem intrinsic_queryComplexity_all_accuracy :
    ∃ d₀ : ℕ, ∃ c : ℝ, 512 ≤ d₀ ∧ 0 < c ∧
      ∀ (d : ℕ) (D δ esc ε : ℝ), (d₀:ℝ) ≤ D → D ≤ d →
        0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 → 0 < ε → ε ≤ currentTailAccuracyThreshold →
        ENNReal.ofReal (c*max 1 (max (Real.sqrt (D/currentScoreLog esc)) (D*esc^2/ε^2))) ≤
          queryComplexity ε (allTimeScoreClass d D δ esc) := by
  obtain ⟨r,cw,hr,hcw,hw⟩ := intrinsic_queryComplexity_window
  obtain ⟨s,cd,hs,hcd,hdense⟩ := intrinsic_queryComplexity_dense_all_accuracy
  let d₀ := max r s
  let c := min (1/4) (min cw cd)
  have hc : 0 < c := lt_min (by norm_num) (lt_min hcw hcd)
  refine ⟨d₀,c,hs.trans (le_max_right _ _),hc,?_⟩
  intro d D δ esc ε hD hDd hδ hδ' he he' hε hεsmall
  have hrD : (r:ℝ) ≤ D := (Nat.cast_le.mpr (le_max_left r s)).trans hD
  have hsD : (s:ℝ) ≤ D := (Nat.cast_le.mpr (le_max_right r s)).trans hD
  have hD512 : 512 ≤ D := (Nat.cast_le.mpr hs).trans hsD
  have hdR : (0:ℝ) < d := by linarith
  have hd : 0 < d := by exact_mod_cast hdR
  have hε' : ε ≤ 1/10 := by
    dsimp [currentTailAccuracyThreshold] at hεsmall
    linarith [currentTailSmallWeight_le_one]
  let S := allTimeScoreClass d D δ esc
  have hOne : ENNReal.ofReal (1/4) ≤ queryComplexity ε S := by
    apply queryComplexity_constant hd (by linarith) hδ hδ' he.le le_rfl hε.le
      (hε'.trans (by norm_num : (1:ℝ)/10 ≤ 1/8)) S
    exact allTimeBothScoresClass_subset d D δ esc 1
  have hWindow := hw d D δ esc ε hrD hDd hδ hδ' he he' hε.le (hε'.trans (by norm_num))
  have hDense := hdense d D δ esc ε hsD hDd hδ hδ' he.le hε hεsmall
  apply SqrtDiffusion.CurrentMatching.general_query_lower_extended _ _ _ hc.le
  · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hOne
  · apply (ENNReal.ofReal_le_ofReal _).trans hWindow
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (Real.sqrt_nonneg _)
  · apply (ENNReal.ofReal_le_ofReal _).trans hDense
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)

end DiffusionLower.CurrentManuscript.PublicPolicy
