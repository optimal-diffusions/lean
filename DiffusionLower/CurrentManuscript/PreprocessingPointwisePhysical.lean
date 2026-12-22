import DiffusionLower.CurrentManuscript.PreprocessingPointwiseRate
import SqrtDiffusion.CurrentMatching.PreprocessingRescaling

/-! Exact physical rescaling for the actual current pointwise preprocessing lower bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SqrtDiffusion.CurrentMatching.Preprocessing
set_option maxHeartbeats 900000

theorem current_pointwise_original_rate :
    ∃ d₀ : ℕ, ∃ cpre c C : ℝ, 1≤d₀ ∧ 0<cpre ∧ 0<c ∧ 1≤C ∧
      ∀ {d N : ℕ}, d₀≤d → (N:ℝ)≤exp (cpre*d) →
      ∀ {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]
      (A : OriginalPrep d N Ω T) (F : OriginalFresh d N T Λ)
      (off : Measure Ω) [IsProbabilityMeasure off] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
      {δ esc risk : ℝ}, 0<δ → δ≤1 → 0<esc → esc≤1 → risk≤49/100 →
      (∀ o s,A.queryCount o s=(N:ℝ≥0∞)) →
      ∀ (useH : Bool) (S : Set (Input d d δ esc)) (q : ℝ≥0∞),
      allTimePointwiseBothScoresClass d d δ esc C ⊆ S →
      (∀ I∈S,(∫⁻x,originalFreshCost A F I.positiveOracle x
        ∂(originalTrainingLaw .clean δ I.prior off).prod fresh)≤q) →
      (∀ I∈S,(∫x,ambientConditionalLoss useH A F fresh I x
        ∂originalTrainingLaw .clean δ I.prior off)≤risk) →
      ENNReal.ofReal (c*max 1 (sqrt ((d:ℝ)/currentScoreLog esc)))≤q := by
  obtain ⟨d₀,cpre,c,C,hd₀,hpre,hc,hC,h⟩ := current_pointwise_original_unit_rate
  refine ⟨d₀,cpre,c,C,hd₀,hpre,hc,hC,?_⟩
  intro d N hd hN Ω Λ T _ _ _ A F off _ fresh _ δ esc risk hδ hδ1 he he1 hrisk hExact useH S q hClass hCost hRisk
  have hd1 : 1≤d := hd₀.trans hd
  let AP := unitNormalizePrep hδ A
  let FP := unitNormalizeFresh hδ F
  apply h hd hN AP FP off fresh he he1 hrisk
  refine ⟨?_,?_,?_⟩
  · intro o s
    dsimp [AP]
    rw [unitNormalizePrep,pullbackAlgorithmSeed_count,undilateAlgorithm_count]
    exact hExact _ _
  · intro I hI
    have hmem := hClass (unitDilationInput_allTimePointwiseBoth hd1 hδ hδ1 I hI)
    rw [unitNormalize_fresh_cost_integral hd1 hδ hδ1 A F off fresh I]
    exact hCost _ hmem
  · intro I hI
    have hmem := hClass (unitDilationInput_allTimePointwiseBoth hd1 hδ hδ1 I hI)
    have hU : (∫x,ambientConditionalLoss useH AP FP fresh I x
        ∂originalTrainingLaw .clean 1 I.prior off)≤risk := by
      rw [unitNormalize_conditional_loss_integral hd1 hδ hδ1 A F off fresh I useH]
      exact hRisk _ hmem
    have hTV : (∫x,ambientConditionalLoss false AP FP fresh I x
        ∂originalTrainingLaw .clean 1 I.prior off)≤
        ∫x,ambientConditionalLoss useH AP FP fresh I x
          ∂originalTrainingLaw .clean 1 I.prior off := by
      cases useH
      · exact le_rfl
      · exact integral_mono (ambientConditionalLoss_integrable false AP FP fresh I _)
          (ambientConditionalLoss_integrable true AP FP fresh I _)
          (ambientConditionalLoss_TV_le_H AP FP fresh I)
    exact hTV.trans hU

end DiffusionLower.CurrentManuscript
