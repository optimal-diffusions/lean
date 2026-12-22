import SqrtDiffusion.CurrentMatching.SupportedWindow
import DiffusionLower.CurrentManuscript.Dilation
import DiffusionLower.Revision20261203.PreprocessingDilationAlgorithm

/-! Transfer the sharpened lower bound to every terminal variance in (0,1].
The simulation uses precisely one physical evaluation per unit-coordinate
evaluation and preserves the actual stopping count for every private seed.
-/

noncomputable section
open MeasureTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript
open Revision20261203

universe u

theorem supported_critical_window_query_allTime :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 1 ≤ d₀ ∧ 0 < c ∧ 1 ≤ C ∧
      ∀ (d : ℕ) (δ esc : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
        (allTimePointwiseBothScoresClass d d δ esc C ∩ {I | RevisedPadding.fitsBall I}) ⊆ S →
        positiveTerminatesOn A μ S → positiveTVOn A μ S ≤ 49 / 100 →
        ENNReal.ofReal (c * Real.sqrt ((d : ℝ) / currentScoreLog esc)) ≤
          positiveCountOn A μ S := by
  obtain ⟨d₀, c, C, hd₀, hc, hC, hunit⟩ := supported_window_unit_query_allTime.{u}
  refine ⟨d₀, c, C, hd₀, hc, hC, ?_⟩
  intro d δ esc hd hδ hδ1 he he1 Ω _ A μ _ S hClass hterm hacc
  have hd1 : 1 ≤ d := hd₀.trans hd
  let T := allTimePointwiseBothScoresClass d d 1 esc C ∩ {I | RevisedPadding.fitsBall I}
  let P : T → S := fun I => ⟨unitDilationInput hd1 hδ hδ1 I.val,
    hClass ⟨unitDilationInput_allTimePointwiseBoth hd1 hδ hδ1 I.val I.property.1,
      unitDilationInput_fitsBall hd1 hδ hδ1 I.val I.property.2⟩⟩
  let B := undilateAlgorithm A hδ (nativePosition δ) nativePosition_measurable
  have horacle (I : T) : (P I).val.positiveOracle = physicalReply δ I.val.positiveOracle hδ :=
    unitDilationInput_oracle hd1 hδ hδ1 I.val
  have hcount (I : T) : B.expectedCount I.val.positiveOracle μ =
      A.expectedCount (P I).val.positiveOracle μ := by
    unfold Algorithm.expectedCount
    apply lintegral_congr
    intro ω
    rw [undilateAlgorithm_count]
    rw [horacle]
  have houtput (I : T) : positiveOutput B μ I.val =
      (positiveOutput A μ (P I).val).map (nativePosition δ) := by
    unfold positiveOutput
    rw [Measure.map_map nativePosition_measurable
      (A.measurable_result' (P I).val.measurable_positiveOracle)]
    congr 1
    funext ω
    rw [undilateAlgorithm_result, horacle]
    rfl
  have htarget (I : T) : (P I).val.target.map (nativePosition δ) = I.val.target :=
    native_target_from_physical hδ I.val.prior
  have htermB : positiveTerminatesOn B μ T := by
    intro I
    have hhalt (ω : Ω) : B.Halts I.val.positiveOracle ω ↔ A.Halts (P I).val.positiveOracle ω := by
      dsimp only [B, undilateAlgorithm]
      rw [Algorithm.halts_simulate]
      rw [horacle]
      rfl
    have hset : {ω | B.Halts I.val.positiveOracle ω}ᶜ =
        {ω | A.Halts (P I).val.positiveOracle ω}ᶜ := by
      ext ω
      exact not_congr (hhalt ω)
    rw [hset]
    exact hterm (P I)
  have haccB : positiveTVOn B μ T ≤ 49 / 100 := by
    apply Real.iSup_le _ (by norm_num : (0 : ℝ) ≤ 49 / 100)
    intro I
    have hh := totalVariationDistance_map_le (P I).val.target (positiveOutput A μ (P I).val)
      (nativePosition δ) nativePosition_measurable
    simp only [htarget I, ← houtput I] at hh
    exact hh.trans ((positive_tv_le_on A μ S (P I)).trans hacc)
  have hcountB : positiveCountOn B μ T ≤ positiveCountOn A μ S := by
    apply iSup_le
    intro I
    rw [hcount]
    exact positive_expectedCount_le_countOn A μ S (P I)
  exact (hunit d esc hd he he1 Ω B μ T (fun _ h => h) htermB haccB).trans hcountB

end DiffusionLower.CurrentManuscript
