import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingTV

/-! Uniform guarantees for the actual low-dimensional padded
hard family. The moment allowance is the published ambient dimension;
only the active coordinates carry signal or score error. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2700000

variable {m p d N : ℕ} {esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

structure OriginalPaddableUnitGuarantees (m d : ℕ) (esc C : ℝ)
    (A : OriginalPrep m N Ω S) (F : OriginalFresh m N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (α : ℝ) (P q : ℝ≥0∞) : Prop where
  offline_bound : ∀ I : OriginalPaddableUnitInput m d esc, I∈originalPaddableUnitClass m d esc C →
    (∫⁻ x, A.queryCount I.positiveOracle x ∂originalTrainingLaw kind 1 I.prior offline)≤P
  fresh_bound : ∀ I : OriginalPaddableUnitInput m d esc, I∈originalPaddableUnitClass m d esc C →
    (∫⁻ x, originalFreshCost A F I.positiveOracle x
      ∂(originalTrainingLaw kind 1 I.prior offline).prod fresh)≤q
  loss_bound : ∀ I : OriginalPaddableUnitInput m d esc, I∈originalPaddableUnitClass m d esc C →
    (∫ x, I.conditionalTV A F fresh x ∂originalTrainingLaw kind 1 I.prior offline)≤α

theorem originalPad_full_observation_law (P : Measure (Euc m)) [IsProbabilityMeasure P]
    (kind : TrainingKind) (offline : Measure Ω) [IsProbabilityMeasure offline] :
    (originalTrainingLaw (N:=N) kind 1 P ((originalPadExtraData kind p N).prod offline)).map
      (originalPadPrepObserve (m:=m) (p:=p) (N:=N) (Ω:=Ω))=
      originalTrainingLaw kind 1 (Dense.embeddedPrior (originalPadDim m p) 1 P) offline := by
  let μ := trainingLaw N (diffusionObservation kind 1 P)
  let ν := originalPadExtraData kind p N
  let e : PairData m N × (PairData p N × Ω) ≃ᵐ (PairData m N × PairData p N) × Ω :=
    MeasurableEquiv.prodAssoc.symm
  let f : (PairData m N × PairData p N) × Ω → PairData (m+p) N × Ω :=
    Prod.map (originalPadDataset m p N) id
  have hf : Measurable f := (originalPadDataset_measurable m p N).prodMap measurable_id
  have h₁ : (μ.prod (ν.prod offline)).map e=(μ.prod ν).prod offline :=
    (measurePreserving_prodAssoc μ ν offline).symm.map_eq
  have h₂ := originalPad_training_data_law (p:=p) (N:=N) P kind
  change (μ.prod (ν.prod offline)).map (f ∘ e)=
    (trainingLaw N (diffusionObservation kind 1 (Dense.embeddedPrior (originalPadDim m p) 1 P))).prod offline
  rw [← Measure.map_map hf e.measurable,h₁]
  unfold f
  rw [← Measure.map_prod_map _ _ (originalPadDataset_measurable m p N) measurable_id,Measure.map_id]
  exact congrArg (fun μ => μ.prod offline) h₂

private theorem originalPadCount_measurable {Q R D O : Type*}
    [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace D] [MeasurableSpace O]
    (A : Algorithm D Q R O) {f : Q → R} (hf : Measurable f) :
    Measurable (A.queryCount f) := by
  classical
  apply Measurable.tsum
  intro i
  exact Measurable.ite (A.measurableSet_active' hf i) measurable_const measurable_const

theorem originalPadUnit_guarantees (hm : 0<m)
    (A : OriginalPrep (m+p) N Ω S) (F : OriginalFresh (m+p) N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    {C α : ℝ} (hC : 1≤C) (P q : ℝ≥0∞)
    (HG : OriginalUniformGuarantees (δ:=1) (esc:=esc) C A F kind offline fresh false α P q) :
    OriginalPaddableUnitGuarantees m (m+p) esc C (originalPadNativePrep A) (originalPadNativeFresh F)
      kind ((originalPadExtraData kind p N).prod offline) fresh α P q := by
  let AP := originalPadNativePrep A
  let FP := originalPadNativeFresh F
  let off := (originalPadExtraData kind p N).prod offline
  let e := originalPadPrepObserve (m:=m) (p:=p) (N:=N) (Ω:=Ω)
  let E : (PairData m N × (PairData p N × Ω)) × Λ → (PairData (m+p) N × Ω) × Λ := Prod.map e id
  have he : Measurable e := originalPadPrepObserve_measurable
  have hE : Measurable E := he.prodMap measurable_id
  have hLaw (I : OriginalPaddableUnitInput m (m+p) esc) :
      (originalTrainingLaw (N:=N) kind 1 I.prior off).map e=
      originalTrainingLaw kind 1 (originalPadUnitInput hm I).prior offline :=
    originalPad_full_observation_law I.prior kind offline
  have hLaw' (I : OriginalPaddableUnitInput m (m+p) esc) :
      ((originalTrainingLaw (N:=N) kind 1 I.prior off).prod fresh).map E=
      (originalTrainingLaw kind 1 (originalPadUnitInput hm I).prior offline).prod fresh := by
    unfold E
    rw [← Measure.map_prod_map _ _ he measurable_id,Measure.map_id,hLaw]
  have hOracle (I : OriginalPaddableUnitInput m (m+p) esc) :
      Measurable (originalPadUnitInput hm I).positiveOracle :=
    (originalPadUnitInput hm I).field_ok.measurable.comp measurable_subtype_coe
  refine ⟨?_,?_,?_⟩
  · intro I hI
    let J := originalPadUnitInput hm I
    have hJ := originalPadUnitInput_regular hm I hC hI
    let l : Λ := Classical.choice (nonempty_of_isProbabilityMeasure fresh)
    have hEq (u : PairData m N × (PairData p N × Ω)) :
        AP.queryCount I.positiveOracle u=A.queryCount J.positiveOracle (e u) :=
      (originalPad_counts_and_output hm I A F u l).2.1
    change (∫⁻ x, AP.queryCount I.positiveOracle x ∂originalTrainingLaw kind 1 I.prior off)≤P
    simp_rw [hEq]
    rw [← lintegral_map (originalPadCount_measurable A (hOracle I)) he,hLaw I]
    exact HG.offline_bound J hJ
  · intro I hI
    let J := originalPadUnitInput hm I
    have hJ := originalPadUnitInput_regular hm I hC hI
    have hEq (u : (PairData m N × (PairData p N × Ω)) × Λ) :
        originalFreshCost AP FP I.positiveOracle u=originalFreshCost A F J.positiveOracle (E u) :=
      (originalPad_counts_and_output hm I A F u.1 u.2).2.2.1
    let z : (PairData (m+p) N × Ω) × Λ → (PairData (m+p) N × S) × Λ :=
      fun u => ((u.1.1,A.result J.positiveOracle u.1),u.2)
    have hz : Measurable z :=
      ((measurable_fst.prodMk (A.measurable_result' (hOracle I))).comp measurable_fst).prodMk measurable_snd
    have hf : Measurable (originalFreshCost A F J.positiveOracle) :=
      (originalPadCount_measurable F (hOracle I)).comp hz
    change (∫⁻ u, originalFreshCost AP FP I.positiveOracle u ∂(originalTrainingLaw kind 1 I.prior off).prod fresh)≤q
    simp_rw [hEq]
    rw [← lintegral_map hf hE,hLaw' I]
    exact HG.fresh_bound J hJ
  · intro I hI
    let J := originalPadUnitInput hm I
    have hJ := originalPadUnitInput_regular hm I hC hI
    let μ : Measure (PairData m N × (PairData p N × Ω)) := originalTrainingLaw kind 1 I.prior off
    let ν : Measure (PairData (m+p) N × Ω) := originalTrainingLaw kind 1 J.prior offline
    let f := ambientConditionalLoss false A F fresh J
    have hf : Integrable f ν := ambientConditionalLoss_integrable false A F fresh J ν
    have hFM : AEStronglyMeasurable f (μ.map e) := (hLaw I).symm ▸ hf.aestronglyMeasurable
    have hFI : Integrable (f ∘ e) μ := (integrable_map_measure hFM he.aemeasurable).1
      ((hLaw I).symm ▸ hf)
    have hv : Integrable (I.conditionalTV AP FP fresh) μ := I.conditionalTV_integrable AP FP fresh μ
    have hS (u : PairData m N × (PairData p N × Ω)) : I.conditionalTV AP FP fresh u≤(f ∘ e) u :=
      originalPadConditionalTV_le hm I A F fresh u
    have H := integral_mono hv hFI hS
    refine H.trans ?_
    change (∫ u, f (e u) ∂μ)≤α
    rw [← integral_map he.aemeasurable hFM,hLaw I]
    exact HG.loss_bound J hJ

end
end DiffusionLower.Revision20261203
