import DiffusionLower.CurrentManuscript.DensePhysicalAllRange
import DiffusionLower.CurrentManuscript.TailWholeField

/-! The unrestricted accuracy-dependent query theorem holds in every positive dimension. -/

noncomputable section
open MeasureTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

universe u

theorem dense_physical_query_every_dimension :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 ≤ esc →
        0 < eps → eps ≤ 1/10 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
        allTimeScoreClass d d δ esc ⊆ S → positiveTerminatesOn A μ S →
        positiveSquaredHellingerOn A μ S ≤ eps^2 →
        ENNReal.ofReal (c*((d:ℝ)*esc^2/eps^2)) ≤ positiveCountOn A μ S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,hlarge⟩ := dense_physical_query_all_accuracy.{u}
  let B := (d₀:ℝ)*currentNecessaryHellingerConstant
  have hB : 0 < B := by dsimp [B]; positivity [currentNecessaryHellingerConstant_pos]
  let c' := min c (1/(4*B))
  refine ⟨c',lt_min hc (by positivity),?_⟩
  intro d δ esc eps hd hδ hδ' he hε hε' Ω _ A μ _ S hClass hTerm hAcc
  have hfloor : ENNReal.ofReal (1/4) ≤ positiveCountOn A μ S := by
    apply constant_query_hellinger (by omega) (by exact_mod_cast hd) hδ hδ' he (by norm_num : (1:ℝ) ≤ 4)
      A μ S ((allTimeBothScoresClass_subset d d δ esc 4).trans hClass) hTerm
    have heps2 : eps^2 ≤ 1/100 := by nlinarith
    exact hAcc.trans (by linarith)
  by_cases hdim : d₀ ≤ d
  · have hb := hlarge d δ esc eps hdim hδ hδ' he hε hε' Ω A μ S
      ((allTimeBothScoresClass_subset d d δ esc C).trans hClass) hTerm hAcc
    apply (ENNReal.ofReal_le_ofReal _).trans hb
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  · have hEst : allTimeEstimatorClass d d δ esc 129 ⊆ S := by
      intro I hI
      exact hClass hI.1
    have hb := necessary_accuracy_pair_hellinger hd hδ hδ' he hε hε' (by norm_num : (129:ℝ) ≤ 129)
      S hEst (pairHellingerGuarantee_of_algorithm A μ S hAcc)
    have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℝ) < d := by linarith
    have hratio10 : (10:ℝ) ≤ (d:ℝ)/(δ*eps) := by
      apply (le_div_iff₀ (by positivity : 0 < δ*eps)).mpr
      have hδε : δ*eps ≤ 1/10 := (mul_le_mul_of_nonneg_right hδ' hε.le).trans (by simpa using hε')
      linarith
    have hlog : 1 ≤ Real.log ((d:ℝ)/(δ*eps)) := by
      have hexp10 : Real.exp 1 ≤ 10 := by linarith [Real.exp_one_lt_d9]
      have hh := Real.log_le_log (Real.exp_pos 1) (hexp10.trans hratio10)
      simpa only [Real.log_exp] using hh
    have hEsq : esc^2 ≤ currentNecessaryHellingerConstant*eps^2 :=
      (le_mul_of_one_le_right (sq_nonneg esc) hlog).trans hb
    have hratio : (d:ℝ)*esc^2/eps^2 ≤ B := by
      apply (div_le_iff₀ (sq_pos_of_pos hε)).mpr
      have hdimR : (d:ℝ) ≤ d₀ := by exact_mod_cast (le_of_lt (lt_of_not_ge hdim))
      have hh := mul_le_mul_of_nonneg_left hEsq (by positivity : 0 ≤ (d:ℝ))
      dsimp [B]
      nlinarith [mul_le_mul_of_nonneg_right hdimR (mul_nonneg currentNecessaryHellingerConstant_pos.le (sq_nonneg eps))]
    apply (ENNReal.ofReal_le_ofReal _).trans hfloor
    have hnonneg : 0 ≤ (d:ℝ)*esc^2/eps^2 := by positivity
    calc
      _ ≤ (1/(4*B))*((d:ℝ)*esc^2/eps^2) := mul_le_mul_of_nonneg_right (min_le_right _ _) hnonneg
      _ ≤ (1/(4*B))*B := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 1/4 := by field_simp

end DiffusionLower.CurrentManuscript
