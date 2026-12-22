import SqrtDiffusion.CurrentMatching.SupportedDenseRange
import SqrtDiffusion.Probability.HellingerContraction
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

theorem supported_dense_physical_query_above_exponential :
    ∃ d₀ : ℕ, ∃ c c₀ C : ℝ, 4 ≤ d₀ ∧ 0 < c ∧ 0 < c₀ ∧ 4 ≤ C ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 → 0 ≤ esc →
        Real.exp (-c₀*d) < eps → eps ≤ 1/10 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
        (allTimeBothScoresClass d d δ esc C ∩ {I | RevisedPadding.fitsBall I}) ⊆ S →
        positiveTerminatesOn A μ S → positiveSquaredHellingerOn A μ S ≤ eps^2 →
        ENNReal.ofReal (c*((d:ℝ)*esc^2/eps^2)) ≤ positiveCountOn A μ S := by
  obtain ⟨d₀,c,c₀,C,hd₀,hc,hc₀,hC,hunit⟩ := supported_dense_unit_query_above_exponential.{u}
  refine ⟨d₀,c,c₀,C,hd₀,hc,hc₀,hC,?_⟩
  intro d δ esc eps hd hδ hδ1 he heps heps1 Ω _ A μ _ S hClass hterm hacc
  have hd1 : 1 ≤ d := (by omega : 1 ≤ d₀).trans hd
  let T := allTimeBothScoresClass d d 1 esc C ∩ {I | RevisedPadding.fitsBall I}
  let P : T → S := fun I => ⟨unitDilationInput hd1 hδ hδ1 I.val,
    hClass ⟨unitDilationInput_allTimeBoth hd1 hδ hδ1 I.val I.property.1,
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
  have haccB : positiveSquaredHellingerOn B μ T ≤ eps^2 := by
    apply Real.iSup_le _ (sq_nonneg eps)
    intro I
    have hh := SqrtDiffusion.squaredHellinger_map_le (P I).val.target (positiveOutput A μ (P I).val)
      (nativePosition δ) nativePosition_measurable
    simp only [htarget I, ← houtput I] at hh
    exact hh.trans ((positive_squaredHellinger_le_on A μ S (P I)).trans hacc)
  have hcountB : positiveCountOn B μ T ≤ positiveCountOn A μ S := by
    apply iSup_le
    intro I
    rw [hcount]
    exact positive_expectedCount_le_countOn A μ S (P I)
  exact (hunit d hd esc eps he heps heps1 Ω B μ T (fun _ h => h) htermB haccB).trans hcountB

end DiffusionLower.CurrentManuscript
