import SqrtDiffusion.CurrentMatching.ExactUnitFloor
import SqrtDiffusion.CurrentMatching.PreprocessingRescaling

/-! Physical OriginalPrep/Fresh exact-score floor. The same chosen
class S is used for ordinary conditional loss and actual fresh expected count. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactModel
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript Preprocessing

theorem exists_original_physical_floor :
    ∃ cpre : ℝ, 0<cpre ∧ ∃ dex : ℕ, ∀ {d N : ℕ}, dex≤d → (N:ℝ)≤Real.exp (cpre*d) →
      ∀ {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]
      (A : OriginalPrep d N Ω T) (F : OriginalFresh d N T Λ)
      (offline : Measure Ω) [IsProbabilityMeasure offline] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
      {δ esc C τ : ℝ}, 0<δ → δ≤1 → 1≤C → τ≤49/100 →
      (∀ o s, A.queryCount o s=(N:ℝ≥0∞)) →
      ∀ (useH : Bool) (S : Set (Input d d δ esc)) (q : ℝ≥0∞),
      exactBothClass d d δ esc C ⊆ S →
      (∀ I∈S, (∫⁻ p, originalFreshCost A F I.positiveOracle p
        ∂(originalTrainingLaw (N:=N) .clean δ I.prior offline).prod fresh)≤q) →
      (∀ I∈S, (∫ p, ambientConditionalLoss useH A F fresh I p
        ∂originalTrainingLaw (N:=N) .clean δ I.prior offline)≤τ) →
      ENNReal.ofReal ((1:ℝ)/8)≤q := by
  obtain ⟨c,hc,d₀,hUnit⟩ := ExactProduct.exists_unit_original_floor
  refine ⟨c,hc,max d₀ 1,?_⟩
  intro d N hd hN Ω Λ T _ _ _ A F offline _ fresh _ δ esc C τ hδ hδ1 hC hτ hExact useH S q hClass hCost hRisk
  have hd1 : 1≤d := (le_max_right _ _).trans hd
  have hd₀ : d₀≤d := (le_max_left _ _).trans hd
  let AP := unitNormalizePrep hδ A
  let FP := unitNormalizeFresh hδ F
  refine hUnit hd₀ hN AP FP offline fresh (esc:=esc) hC ?_ q ?_ ?_
  · intro o s
    dsimp [AP]
    rw [unitNormalizePrep,pullbackAlgorithmSeed_count,undilateAlgorithm_count]
    exact hExact _ _
  · intro I hI
    have hmem := hClass (dilation_exactBoth hd1 hδ hδ1 I hI)
    rw [unitNormalize_fresh_cost_integral hd1 hδ hδ1 A F offline fresh I]
    exact hCost _ hmem
  · intro I hI
    have hmem := hClass (dilation_exactBoth hd1 hδ hδ1 I hI)
    have hU : (∫ p, ambientConditionalLoss useH AP FP fresh I p
        ∂originalTrainingLaw (N:=N) .clean 1 I.prior offline)≤τ := by
      rw [unitNormalize_conditional_loss_integral hd1 hδ hδ1 A F offline fresh I useH]
      exact hRisk _ hmem
    have hTV : (∫ p, ambientConditionalLoss false AP FP fresh I p
        ∂originalTrainingLaw (N:=N) .clean 1 I.prior offline) ≤
        ∫ p, ambientConditionalLoss useH AP FP fresh I p
          ∂originalTrainingLaw (N:=N) .clean 1 I.prior offline := by
      cases useH
      · exact le_rfl
      · exact integral_mono (ambientConditionalLoss_integrable false AP FP fresh I _)
          (ambientConditionalLoss_integrable true AP FP fresh I _)
          (ambientConditionalLoss_TV_le_H AP FP fresh I)
    exact hTV.trans (hU.trans hτ)

end SqrtDiffusion.CurrentMatching.ExactModel
