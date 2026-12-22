import DiffusionLower.CurrentManuscript.WindowPhysical
import DiffusionLower.CurrentManuscript.DenseEveryDimension

/-! The critical-window rate in every positive dimension on the unrestricted all-time class. -/

noncomputable section
open MeasureTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

universe u

theorem positive_tv_le_of_squaredHellinger {d : ℕ} {D δ esc ε : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc)) (hε : 0 ≤ ε)
    (hAcc : positiveSquaredHellingerOn A μ S ≤ ε^2) : positiveTVOn A μ S ≤ ε := by
  apply Real.iSup_le _ hε
  intro I
  exact (totalVariationDistance_le_sqrt_squaredHellinger _ _).trans
    (Real.sqrt_le_iff.mpr ⟨hε,(positive_squaredHellinger_le_on A μ S I).trans hAcc⟩)

theorem critical_window_query_every_dimension :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
        0 < eps → eps ≤ 1/10 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
        allTimeScoreClass d d δ esc ⊆ S → positiveTerminatesOn A μ S →
        positiveSquaredHellingerOn A μ S ≤ eps^2 →
        ENNReal.ofReal (c*Real.sqrt ((d:ℝ)/currentScoreLog esc)) ≤ positiveCountOn A μ S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,hlarge⟩ := critical_window_query_allTime.{u}
  have hd₀R : (0:ℝ) < d₀ := by exact_mod_cast (show 0 < d₀ by omega)
  let B := Real.sqrt (d₀:ℝ)
  have hB : 0 < B := Real.sqrt_pos.mpr hd₀R
  let c' := min c (1/(4*B))
  refine ⟨c',lt_min hc (by positivity),?_⟩
  intro d δ esc eps hd hδ hδ' he he' hε hε' Ω _ A μ _ S hClass hTerm hAcc
  have hTV := positive_tv_le_of_squaredHellinger A μ S hε.le hAcc
  by_cases hdim : d₀ ≤ d
  · have hWin : allTimePointwiseBothScoresClass d d δ esc C ⊆ S := by
      intro I hI
      exact hClass hI.2.1
    have hb := hlarge d δ esc hdim hδ hδ' he he' Ω A μ S hWin hTerm (hTV.trans (by linarith))
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))).trans hb
  · have hfloor : ENNReal.ofReal (1/4) ≤ positiveCountOn A μ S := by
      apply constant_query_hellinger (by omega) (by exact_mod_cast hd) hδ hδ' he.le (by norm_num : (1:ℝ) ≤ 4)
        A μ S ((allTimeBothScoresClass_subset d d δ esc 4).trans hClass) hTerm
      have heps2 : eps^2 ≤ 1/100 := by nlinarith
      exact hAcc.trans (by linarith)
    have hLog : 1 ≤ currentScoreLog esc := by
      dsimp [currentScoreLog]
      linarith [Real.log_nonpos he.le he']
    have hdimR : (d:ℝ) ≤ d₀ := by exact_mod_cast (le_of_lt (lt_of_not_ge hdim))
    have hratio : Real.sqrt ((d:ℝ)/currentScoreLog esc) ≤ B := by
      apply Real.sqrt_le_sqrt
      apply (div_le_iff₀ (by linarith : 0 < currentScoreLog esc)).mpr
      nlinarith
    apply (ENNReal.ofReal_le_ofReal _).trans hfloor
    calc
      _ ≤ (1/(4*B))*Real.sqrt ((d:ℝ)/currentScoreLog esc) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ (1/(4*B))*B := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 1/4 := by field_simp

end DiffusionLower.CurrentManuscript
