import DiffusionLower.Revision20261203.PreprocessingUnitDilationPrograms

/-! The original uniform-protocol budget and accuracy proofs transport
from physical variance δ to unit terminal variance without charging
queries, conditioning on extra data, or changing the saved state. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2800000

variable {d N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

private theorem exact_count_measurable {D Q V O : Type*}
    [MeasurableSpace D] [MeasurableSpace Q] [MeasurableSpace V] [MeasurableSpace O]
    (A : Algorithm D Q V O) {f : Q → V} (hf : Measurable f) :
    Measurable (A.queryCount f) := by
  classical
  apply Measurable.tsum
  intro i
  exact Measurable.ite (A.measurableSet_active' hf i) measurable_const measurable_const

theorem unitNormalize_original_guarantees (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh] (useH : Bool) (α C : ℝ) (P q : ℝ≥0∞)
    (HG : OriginalUniformGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh useH α P q) :
    OriginalUniformGuarantees (δ:=1) (esc:=esc) C (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F)
      kind offline fresh useH α P q := by
  let AP := unitNormalizePrep hδ A
  let FP := unitNormalizeFresh hδ F
  let e := physicalOfflineSeed (d:=d) (N:=N) (Ω:=Ω) δ
  have he : Measurable e := physicalOfflineSeed_measurable
  let E : (PairData d N × Ω) × Λ → (PairData d N × Ω) × Λ := Prod.map e id
  have hE : Measurable E := he.prodMap measurable_id
  have hLaw (I : Input d d 1 esc) :
      (originalTrainingLaw (N:=N) kind 1 I.prior offline).map e=
      originalTrainingLaw kind δ (unitDilationInput hd hδ hδ1 I).prior offline :=
    unitDilationTrainingLaw hd hδ hδ1 I kind offline
  have hLaw' (I : Input d d 1 esc) :
      ((originalTrainingLaw (N:=N) kind 1 I.prior offline).prod fresh).map E=
      (originalTrainingLaw kind δ (unitDilationInput hd hδ hδ1 I).prior offline).prod fresh := by
    unfold E
    rw [← Measure.map_prod_map _ _ he measurable_id,Measure.map_id,hLaw]
  have hOracle (I : Input d d 1 esc) :
      Measurable (unitDilationInput hd hδ hδ1 I).positiveOracle :=
    (unitDilationInput hd hδ hδ1 I).field_ok.measurable.comp measurable_subtype_coe
  refine ⟨?_,?_,?_⟩
  · intro I hI
    let J := unitDilationInput hd hδ hδ1 I
    have hJ := unitDilationInput_regular hd hδ hδ1 I hI
    let l : Λ := Classical.choice (nonempty_of_isProbabilityMeasure fresh)
    have hEq (p : PairData d N × Ω) : AP.queryCount I.positiveOracle p=A.queryCount J.positiveOracle (e p) :=
      (unitNormalize_exact_counts_and_output hd hδ hδ1 A F I p.1 p.2 l).2.1
    change (∫⁻ p, AP.queryCount I.positiveOracle p ∂originalTrainingLaw kind 1 I.prior offline)≤P
    simp_rw [hEq]
    rw [← lintegral_map (exact_count_measurable A (hOracle I)) he,hLaw I]
    exact HG.offline_bound J hJ
  · intro I hI
    let J := unitDilationInput hd hδ hδ1 I
    have hJ := unitDilationInput_regular hd hδ hδ1 I hI
    have hEq (p : (PairData d N × Ω) × Λ) :
        originalFreshCost AP FP I.positiveOracle p=originalFreshCost A F J.positiveOracle (E p) :=
      (unitNormalize_exact_counts_and_output hd hδ hδ1 A F I p.1.1 p.1.2 p.2).2.2.1
    let z : (PairData d N × Ω) × Λ → (PairData d N × S) × Λ :=
      fun p => ((p.1.1,A.result J.positiveOracle p.1),p.2)
    have hz : Measurable z :=
      ((measurable_fst.prodMk (A.measurable_result' (hOracle I))).comp measurable_fst).prodMk measurable_snd
    have hf : Measurable (originalFreshCost A F J.positiveOracle) :=
      (exact_count_measurable F (hOracle I)).comp hz
    change (∫⁻ p, originalFreshCost AP FP I.positiveOracle p ∂(originalTrainingLaw kind 1 I.prior offline).prod fresh)≤q
    simp_rw [hEq]
    rw [← lintegral_map hf hE,hLaw' I]
    exact HG.fresh_bound J hJ
  · intro I hI
    let J := unitDilationInput hd hδ hδ1 I
    have hJ := unitDilationInput_regular hd hδ hδ1 I hI
    let μ : Measure (PairData d N × Ω) := originalTrainingLaw kind 1 I.prior offline
    let ν : Measure (PairData d N × Ω) := originalTrainingLaw kind δ J.prior offline
    let f := ambientConditionalLoss useH A F fresh J
    have hf : AEStronglyMeasurable f (μ.map e) :=
      (hLaw I).symm ▸ (ambientConditionalLoss_integrable useH A F fresh J ν).aestronglyMeasurable
    have hEq (p : PairData d N × Ω) : ambientConditionalLoss useH AP FP fresh I p=f (e p) :=
      unitNormalize_exact_conditional_loss hd hδ hδ1 A F I fresh useH p
    change (∫ p, ambientConditionalLoss useH AP FP fresh I p ∂μ)≤α
    simp_rw [hEq]
    rw [← integral_map he.aemeasurable hf,hLaw I]
    exact HG.loss_bound J hJ

end
end DiffusionLower.Revision20261203
