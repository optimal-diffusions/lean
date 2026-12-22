import DiffusionLower.Revision20261203.AmbientEndpoint
import DiffusionLower.Revision20261203.CompactIntrinsicEndpoint
import DiffusionLower.Revision20261203.IntrinsicHellingerQuery
import DiffusionLower.Revision20261203.FullRangeRemainder
import DiffusionLower.Main.RevisedIntrinsicForward

/-! Combine the new necessary score conditions with the existing actual
window-search, rare-mass and first-query obstructions, with no polynomial
lower bound on the admissible score error. -/

open MeasureTheory Real SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

open RevisedPadding

universe u

private theorem hellinger_restrict_of_le {d : ℕ} {D δ esc ε : ℝ} {Ω : Type u}
    [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S T : Set (Input d D δ esc)}
    (hST : S ⊆ T) (hε : 0 ≤ ε) (hT : positiveSquaredHellingerOn A μ T ≤ ε) :
    positiveSquaredHellingerOn A μ S ≤ ε := by
  apply Real.iSup_le _ hε
  intro I
  exact (positive_squaredHellinger_le_on A μ T ⟨I.val,hST I.property⟩).trans hT

theorem intrinsic_full_range_query_from_feasibility (K : ℝ) (hK : 0 < K) :
    ∃ d₀ : ℕ, ∃ c C₀ : ℝ, 1 ≤ d₀ ∧ 0 < c ∧ 1 ≤ C₀ ∧
      ∀ (d : ℕ) (D δ esc ε C : ℝ), (d₀:ℝ) ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < ε → ε ≤ 1/16 → C₀ ≤ C →
        esc^2 ≤ K*ε^2/min D (log (d/(δ*ε))) →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := intrinsicBothScoresClass d D δ esc C
          positiveTerminatesOn A μ S → positiveSquaredHellingerOn A μ S ≤ ε^2 →
          ENNReal.ofReal (c*max 1 (max (windowTerm D esc) (D*esc^2/ε^2))) ≤
            positiveCountOn A μ S := by
  obtain ⟨d₀,C₀,hC₀,hd₀,hQuery⟩ := intrinsic_query_hellinger_with_remainder
  let F := max 2 (K*max 1 (6/Dense.Revised.tailRate))
  have hF : 1 ≤ F := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  refine ⟨d₀,intrinsicQueryConstant/F,C₀,hd₀,div_pos intrinsicQueryConstant_pos
    (zero_lt_one.trans_le hF),hC₀,?_⟩
  intro d D δ esc ε C hD hDd hδ hδ1 he he1 hε hε1 hC hScore Ω _ A μ _ S hTerm hRisk
  have hD1 : 1 ≤ D := (show (1:ℝ) ≤ d₀ by exact_mod_cast hd₀).trans hD
  have hd : 1 ≤ d := by exact_mod_cast hD1.trans hDd
  have hSub : intrinsicBothScoresClass d D δ esc C₀ ⊆ S :=
    intrinsicBoth_mono (zero_le_one.trans hD1) hδ hC
  have hRate := (hQuery d D δ esc ε hD hDd hδ hδ1 he he1 hε hε1 Ω A μ
    (term_mono A μ hSub hTerm) (hellinger_restrict_of_le A μ hSub (sq_nonneg _) hRisk)).trans
      (count_mono A μ hSub)
  exact remove_rate hF intrinsicQueryConstant_pos
    (intrinsic_mass_remove_full_accuracy hd hδ hδ1 hε hε1 (zero_lt_one.trans_le hD1) hK hScore)
    hRate

/-- December 3 compact intrinsic Hellinger query rate, with no exponential
remainder and no lower bound on ε or esc. -/
theorem intrinsic_full_range_hellinger_query :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 512 ≤ d₀ ∧ 0 < c ∧ 19 ≤ C ∧
      ∀ (d : ℕ) (D δ esc ε : ℝ), (d₀:ℝ) ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < ε → ε ≤ exp (-64)/32 → ε ≤ 1/1024 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := intrinsicBothScoresClass d D δ esc C
          positiveTerminatesOn A μ S → positiveSquaredHellingerOn A μ S ≤ ε^2 →
          ENNReal.ofReal (c*max 1 (max (windowTerm D esc) (D*esc^2/ε^2))) ≤
            positiveCountOn A μ S := by
  obtain ⟨d₀,c,C₀,hd₀,hc,_,hQuery⟩ :=
    intrinsic_full_range_query_from_feasibility (65536:ℝ) (by norm_num)
  let C := max 19 C₀
  refine ⟨max 512 d₀,c,C,le_max_left _ _,hc,le_max_left _ _,?_⟩
  intro d D δ esc ε hD hDd hδ hδ1 he he1 hε hε0 hε1 Ω _ A μ _ S hTerm hRisk
  have hD0 : (d₀:ℝ) ≤ D := (show (d₀:ℝ) ≤ ((max 512 d₀ : ℕ):ℝ) by
    exact_mod_cast le_max_right 512 d₀).trans hD
  have hD512 : (512:ℝ) ≤ D := (show (512:ℝ) ≤ ((max 512 d₀ : ℕ):ℝ) by
    exact_mod_cast le_max_left 512 d₀).trans hD
  have hd : 1 ≤ d := by exact_mod_cast (show (1:ℝ) ≤ d by linarith)
  have hC : intrinsicBothScoresClass d D δ esc 19 ⊆ S :=
    intrinsicBoth_mono (by linarith) hδ (le_max_left _ _)
  have hScore := (intrinsic_hellinger_necessary_score_accuracy A μ hd hδ hδ1 hD512
    hε hε0 hε1 (hellinger_restrict_of_le A μ hC (sq_nonneg _) hRisk)).le
  exact hQuery d D δ esc ε C hD0 hDd hδ hδ1 he he1 hε (hε1.trans (by norm_num))
    (le_max_right _ _) hScore Ω A μ hTerm hRisk

/-- December 3 ambient Theorem 4.5: the full-range Hellinger query lower
bound, together with the stronger ambient necessary score tolerance. -/
theorem ambient_full_range_hellinger_query :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 1 ≤ d₀ ∧ 0 < c ∧ 3072 ≤ C ∧
      ∀ (d : ℕ) (δ esc ε : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < ε → ε ≤ exp (-64)/32 → ε ≤ 1/1024 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := revisedBothScoresClass d d δ esc C
          positiveTerminatesOn A μ S → positiveSquaredHellingerOn A μ S ≤ ε^2 →
          esc^2 < 20480*ε^2/log (d/(δ*ε)) ∧
          ENNReal.ofReal (c*max 1 (max (windowTerm d esc) ((d:ℝ)*esc^2/ε^2))) ≤
            positiveCountOn A μ S := by
  obtain ⟨d₀,c,C₀,hd₀,hc,_,hQuery⟩ :=
    intrinsic_full_range_query_from_feasibility (20480:ℝ) (by norm_num)
  let C := max 3072 C₀
  refine ⟨d₀,c,C,hd₀,hc,le_max_left _ _,?_⟩
  intro d δ esc ε hd hδ hδ1 he he1 hε hε0 hε1 Ω _ A μ _ S hTerm hRisk
  have hd1 : 1 ≤ d := hd₀.trans hd
  have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from zero_lt_one.trans_le hd1)
  have hSub : revisedBothScoresClass d d δ esc 3072 ⊆ S :=
    intrinsicBoth_mono (Nat.cast_nonneg _) hδ (le_max_left _ _)
  have hScore := ambient_hellinger_necessary_score_accuracy A μ hd1 hδ hδ1 hε hε0 hε1
    (hellinger_restrict_of_le A μ hSub (sq_nonneg _) hRisk)
  refine ⟨hScore, hQuery d d δ esc ε C (by exact_mod_cast hd) le_rfl hδ hδ1 he he1 hε
    (hε1.trans (by norm_num)) (le_max_right _ _) ?_ Ω A μ hTerm hRisk⟩
  have hL : 0 < log (d/(δ*ε)) := by
    have h : 1 < 1/ε := (lt_div_iff₀ hε).2 (by linarith)
    have hOld : log (1/ε) ≤ paperAccuracyLog d δ ε := by
      simpa only [one_div] using log_inv_eps_le_accuracyLog hd1 hδ hδ1 hε
    exact (log_pos h).trans_le (hOld.trans (ambient_log_dominates_previous hd1 hδ hδ1 hε))
  exact hScore.le.trans (div_le_div_of_nonneg_left (by positivity) (lt_min hdR hL) (min_le_right _ _))

end
end DiffusionLower.Revision20261203
