import SqrtDiffusion.CurrentMatching.PreprocessingTransport
import DiffusionLower.Revision20261203.PreprocessingUnitDilationPrograms

/-! Exact count and conditional-loss equalities under the source physical
normalization. These are per-input identities, with no legacy uniform-class
hypothesis and no change to the saved observations or independent seeds. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203

private theorem algorithm_count_measurable {Ω Q R O : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]
    (A : Algorithm Ω Q R O) {f : Q → R} (hf : Measurable f) : Measurable (A.queryCount f) := by
  classical
  apply Measurable.tsum
  intro n
  exact Measurable.ite (A.measurableSet_active' hf n) measurable_const measurable_const

variable {d N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem unitNormalize_fresh_cost_integral (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (I : Input d d 1 esc) :
    (∫⁻ p, originalFreshCost (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) I.positiveOracle p
      ∂(originalTrainingLaw (N:=N) .clean 1 I.prior offline).prod fresh) =
    (∫⁻ p, originalFreshCost A F (unitDilationInput hd hδ hδ1 I).positiveOracle p
      ∂(originalTrainingLaw (N:=N) .clean δ (unitDilationInput hd hδ hδ1 I).prior offline).prod fresh) := by
  let J := unitDilationInput hd hδ hδ1 I
  let e := physicalOfflineSeed (d:=d) (N:=N) (Ω:=Ω) δ
  let E := Prod.map e (id : Λ → Λ)
  have he : Measurable e := physicalOfflineSeed_measurable
  have hE : Measurable E := he.prodMap measurable_id
  have hLaw := unitDilationTrainingLaw (N:=N) hd hδ hδ1 I .clean offline
  have hProd : ((originalTrainingLaw (N:=N) .clean 1 I.prior offline).prod fresh).map E =
      (originalTrainingLaw (N:=N) .clean δ J.prior offline).prod fresh := by
    rw [← Measure.map_prod_map _ _ he measurable_id,Measure.map_id,hLaw]
  have hz : Measurable (fun p : (PairData d N × Ω) × Λ => ((p.1.1,A.result J.positiveOracle p.1),p.2)) :=
    ((measurable_fst.prodMk (A.measurable_result' J.measurable_positiveOracle)).comp measurable_fst).prodMk measurable_snd
  have hc : Measurable (originalFreshCost A F J.positiveOracle) :=
    (algorithm_count_measurable F J.measurable_positiveOracle).comp hz
  have hEq (p : (PairData d N × Ω) × Λ) :
      originalFreshCost (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) I.positiveOracle p =
        originalFreshCost A F J.positiveOracle (E p) :=
    (unitNormalize_exact_counts_and_output hd hδ hδ1 A F I p.1.1 p.1.2 p.2).2.2.1
  simp_rw [hEq]
  rw [← lintegral_map hc hE,hProd]

theorem unitNormalize_conditional_loss_integral (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (I : Input d d 1 esc) (useH : Bool) :
    (∫ p, ambientConditionalLoss useH (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) fresh I p
      ∂originalTrainingLaw (N:=N) .clean 1 I.prior offline) =
    (∫ p, ambientConditionalLoss useH A F fresh (unitDilationInput hd hδ hδ1 I) p
      ∂originalTrainingLaw (N:=N) .clean δ (unitDilationInput hd hδ hδ1 I).prior offline) := by
  let J := unitDilationInput hd hδ hδ1 I
  let e := physicalOfflineSeed (d:=d) (N:=N) (Ω:=Ω) δ
  let μ := originalTrainingLaw (N:=N) .clean 1 I.prior offline
  let ν := originalTrainingLaw (N:=N) .clean δ J.prior offline
  have he : Measurable e := physicalOfflineSeed_measurable
  have hLaw : μ.map e = ν := unitDilationTrainingLaw hd hδ hδ1 I .clean offline
  have hf : AEStronglyMeasurable (ambientConditionalLoss useH A F fresh J) (μ.map e) :=
    hLaw.symm ▸ (ambientConditionalLoss_integrable useH A F fresh J ν).aestronglyMeasurable
  have hEq (p : PairData d N × Ω) :
      ambientConditionalLoss useH (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) fresh I p =
      ambientConditionalLoss useH A F fresh J (e p) :=
    unitNormalize_exact_conditional_loss hd hδ hδ1 A F I fresh useH p
  simp_rw [hEq]
  rw [← integral_map he.aemeasurable hf,hLaw]

end SqrtDiffusion.CurrentMatching.Preprocessing
