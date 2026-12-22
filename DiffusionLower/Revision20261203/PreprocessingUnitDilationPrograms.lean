import DiffusionLower.Revision20261203.PreprocessingUnitDilationInput

/-! Exact positive-query unit simulation of a physical algorithm.
It keeps both actual stored state and the query count on every seed. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1550000

variable {d N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def unitNormalizePrep (hδ : 0<δ) (A : OriginalPrep d N Ω S) : OriginalPrep d N Ω S :=
  pullbackAlgorithmSeed (undilateAlgorithm A hδ id measurable_id)
    (physicalOfflineSeed δ) physicalOfflineSeed_measurable

def unitNormalizeFresh (hδ : 0<δ) (F : OriginalFresh d N S Λ) : OriginalFresh d N S Λ :=
  pullbackAlgorithmSeed (undilateAlgorithm F hδ (nativePosition δ) nativePosition_measurable)
    (physicalFreshSeed δ) physicalFreshSeed_measurable

theorem unitNormalize_exact_counts_and_output (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (I : Input d d 1 esc) (D : PairData d N) (ω : Ω) (l : Λ) :
    let AP := unitNormalizePrep hδ A
    let FP := unitNormalizeFresh hδ F
    let J := unitDilationInput hd hδ hδ1 I
    let DP := physicalDataset δ D
    let saved := A.result J.positiveOracle (DP,ω)
    let savedN := AP.result I.positiveOracle (D,ω)
    savedN=saved ∧
    AP.queryCount I.positiveOracle (D,ω)=A.queryCount J.positiveOracle (DP,ω) ∧
    FP.queryCount I.positiveOracle ((D,savedN),l) = F.queryCount J.positiveOracle ((DP,saved),l) ∧
    FP.result I.positiveOracle ((D,savedN),l) =
      nativePosition δ (F.result J.positiveOracle ((DP,saved),l)) := by
  intro AP FP J DP saved savedN
  have hF : J.positiveOracle=physicalReply δ I.positiveOracle hδ := unitDilationInput_oracle hd hδ hδ1 I
  have hS : savedN=saved := by
    unfold savedN AP unitNormalizePrep saved
    simp only [pullbackAlgorithmSeed_result,undilateAlgorithm_result,id_eq,hF]
    rfl
  refine ⟨hS,?_,?_,?_⟩
  · simp only [AP,unitNormalizePrep,pullbackAlgorithmSeed_count,undilateAlgorithm_count,hF]
    rfl
  · rw [hS]
    simp only [FP,unitNormalizeFresh,pullbackAlgorithmSeed_count,undilateAlgorithm_count,hF]
    rfl
  · rw [hS]
    simp only [FP,unitNormalizeFresh,pullbackAlgorithmSeed_result,undilateAlgorithm_result,hF]
    rfl

theorem unitNormalize_exact_conditional_output (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (I : Input d d 1 esc) (fresh : Measure Λ) (s : PairData d N × Ω) :
    let J := unitDilationInput hd hδ hδ1 I
    ambientConditionalOutput (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) fresh I.field s =
      (ambientConditionalOutput A F fresh J.field (physicalOfflineSeed δ s)).map (nativePosition δ) := by
  intro J
  let f := J.positiveOracle
  have hF : Measurable f := J.field_ok.1.comp (measurable_subtype_coe :
    Measurable (Subtype.val : PositiveQuery d → Query d))
  let p := physicalOfflineSeed δ s
  let g : Λ → Euc d := fun l => F.result f ((p.1,A.result f p),l)
  have hg : Measurable g := (F.measurable_result' hF).comp (measurable_const.prodMk measurable_id)
  change fresh.map _=(fresh.map g).map _
  rw [Measure.map_map nativePosition_measurable hg]
  congr 1
  funext l
  exact (unitNormalize_exact_counts_and_output hd hδ hδ1 A F I s.1 s.2 l).2.2.2

theorem unitNormalize_exact_conditional_loss (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (I : Input d d 1 esc) (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (useH : Bool) (s : PairData d N × Ω) :
    ambientConditionalLoss useH (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) fresh I s =
      ambientConditionalLoss useH A F fresh (unitDilationInput hd hδ hδ1 I) (physicalOfflineSeed δ s) := by
  let J := unitDilationInput hd hδ hδ1 I
  let Q := ambientConditionalOutputKernel A F fresh J.field J.field_ok.1
  let QN := ambientConditionalOutputKernel (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) fresh
    I.field I.field_ok.1
  let _ : IsMarkovKernel Q := ambientConditionalOutputKernel_markov A F fresh J.field J.field_ok.1
  let _ : IsMarkovKernel QN := ambientConditionalOutputKernel_markov (unitNormalizePrep hδ A)
    (unitNormalizeFresh hδ F) fresh I.field I.field_ok.1
  have hQ : QN s=(Q (physicalOfflineSeed δ s)).map (nativePosition δ) :=
    unitNormalize_exact_conditional_output hd hδ hδ1 A F I fresh s
  have hA := physical_accuracy_eq_native_accuracy hδ I.prior (Q (physicalOfflineSeed δ s))
  change (if useH then sqrt (squaredHellinger I.target (QN s)) else totalVariationDistance I.target (QN s))=
    (if useH then sqrt (squaredHellinger J.target (Q (physicalOfflineSeed δ s)))
      else totalVariationDistance J.target (Q (physicalOfflineSeed δ s)))
  let Qmap := (Q (physicalOfflineSeed δ s)).map (nativePosition δ)
  let _ : IsProbabilityMeasure Qmap :=
    (Measure.isProbabilityMeasure_map_iff nativePosition_measurable.aemeasurable).2 inferInstance
  have hCongr (U V : Measure (Euc d)) [IsProbabilityMeasure U] [IsProbabilityMeasure V]
      (h : U=V) :
      (if useH then sqrt (squaredHellinger I.target U) else totalVariationDistance I.target U)=
        (if useH then sqrt (squaredHellinger I.target V) else totalVariationDistance I.target V) := by
    subst V
    rfl
  refine (hCongr (QN s) Qmap hQ).trans ?_
  cases useH
  · exact hA.1
  · exact hA.2

end
end DiffusionLower.Revision20261203
