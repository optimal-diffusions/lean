import DiffusionLower.CurrentManuscript.WindowEveryDimension

/-! Simultaneous constant, critical-window, and accuracy-dependent query bounds. -/

noncomputable section
open MeasureTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

universe u

private theorem three_query_bounds {q : ℝ≥0∞} {c cw cd w v : ℝ}
    (hc : 0 ≤ c) (hc0 : c ≤ 1/4) (hcw : c ≤ cw) (hcd : c ≤ cd)
    (hw : 0 ≤ w) (hv : 0 ≤ v)
    (h0 : ENNReal.ofReal (1/4) ≤ q) (h1 : ENNReal.ofReal (cw*w) ≤ q)
    (h2 : ENNReal.ofReal (cd*v) ≤ q) :
    ENNReal.ofReal (c*max 1 (max w v)) ≤ q := by
  rw [mul_max_of_nonneg _ _ hc,mul_one,mul_max_of_nonneg _ _ hc,
    ENNReal.ofReal_max,ENNReal.ofReal_max]
  exact max_le ((ENNReal.ofReal_le_ofReal hc0).trans h0)
    (max_le ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcw hw)).trans h1)
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcd hv)).trans h2))

theorem general_query_every_dimension :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
        0 < eps → eps ≤ 1/10 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
        allTimeScoreClass d d δ esc ⊆ S → positiveTerminatesOn A μ S →
        positiveSquaredHellingerOn A μ S ≤ eps^2 →
        ENNReal.ofReal (c*max 1 (max (Real.sqrt ((d:ℝ)/currentScoreLog esc))
          ((d:ℝ)*esc^2/eps^2))) ≤ positiveCountOn A μ S := by
  obtain ⟨cw,hcw,hwindow⟩ := critical_window_query_every_dimension.{u}
  obtain ⟨cd,hcd,hdense⟩ := dense_physical_query_every_dimension.{u}
  let c := min (1/4) (min cw cd)
  have hc : 0 < c := lt_min (by norm_num) (lt_min hcw hcd)
  refine ⟨c,hc,?_⟩
  intro d δ esc eps hd hδ hδ' he he' hε hε' Ω _ A μ _ S hClass hTerm hAcc
  have hw := hwindow d δ esc eps hd hδ hδ' he he' hε hε' Ω A μ S hClass hTerm hAcc
  have hv := hdense d δ esc eps hd hδ hδ' he.le hε hε' Ω A μ S hClass hTerm hAcc
  have h0 : ENNReal.ofReal (1/4) ≤ positiveCountOn A μ S := by
    apply constant_query_hellinger (by omega) (by exact_mod_cast hd) hδ hδ' he.le (by norm_num : (1:ℝ) ≤ 4)
      A μ S ((allTimeBothScoresClass_subset d d δ esc 4).trans hClass) hTerm
    have heps2 : eps^2 ≤ 1/100 := by nlinarith
    exact hAcc.trans (by linarith)
  exact three_query_bounds hc.le (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (Real.sqrt_nonneg _) (by positivity) h0 hw hv

theorem general_query_paired :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 4 ≤ d₀ ∧ 0 < c ∧ 258 ≤ C ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
        0 < eps → eps ≤ 1/10 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
        allTimeBothScoresClass d d δ esc C ⊆ S → positiveTerminatesOn A μ S →
        positiveSquaredHellingerOn A μ S ≤ eps^2 →
        ENNReal.ofReal (c*max 1 (max (Real.sqrt ((d:ℝ)/currentScoreLog esc))
          ((d:ℝ)*esc^2/eps^2))) ≤ positiveCountOn A μ S := by
  obtain ⟨rw,cw,Cw,hrw,hcw,hCw,hwindow⟩ := critical_window_query_allTime.{u}
  obtain ⟨rd,cd,Cd,hrd,hcd,hCd,hdense⟩ := dense_physical_query_all_accuracy.{u}
  let r := max rw rd
  let C := max Cw Cd
  let c := min (1/4) (min cw cd)
  have hc : 0 < c := lt_min (by norm_num) (lt_min hcw hcd)
  refine ⟨r,c,C,hrd.trans (le_max_right _ _),hc,hCd.trans (le_max_right _ _),?_⟩
  intro d δ esc eps hd hδ hδ' he he' hε hε' Ω _ A μ _ S hClass hTerm hAcc
  have hdw := (le_max_left rw rd).trans hd
  have hdd := (le_max_right rw rd).trans hd
  have hd1 : 1 ≤ d := hrw.trans hdw
  have hwclass : allTimePointwiseBothScoresClass d d δ esc Cw ⊆ S := by
    intro I hI
    exact hClass (allTimeBothScoresClass_mono hδ.le (le_max_left Cw Cd) hI.2)
  have hdclass : allTimeBothScoresClass d d δ esc Cd ⊆ S :=
    (allTimeBothScoresClass_mono hδ.le (le_max_right Cw Cd)).trans hClass
  have hTV := positive_tv_le_of_squaredHellinger A μ S hε.le hAcc
  have hw := hwindow d δ esc hdw hδ hδ' he he' Ω A μ S hwclass hTerm (hTV.trans (by linarith))
  have hv := hdense d δ esc eps hdd hδ hδ' he.le hε hε' Ω A μ S hdclass hTerm hAcc
  have h0 : ENNReal.ofReal (1/4) ≤ positiveCountOn A μ S := by
    apply constant_query_hellinger (by omega) (by exact_mod_cast hd1) hδ hδ' he.le (by dsimp [C]; linarith [le_max_right Cw Cd])
      A μ S hClass hTerm
    have heps2 : eps^2 ≤ 1/100 := by nlinarith
    exact hAcc.trans (by linarith)
  exact three_query_bounds hc.le (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (Real.sqrt_nonneg _) (by positivity) h0 hw hv

end DiffusionLower.CurrentManuscript
