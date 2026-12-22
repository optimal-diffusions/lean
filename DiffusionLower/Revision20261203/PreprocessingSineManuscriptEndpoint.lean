import DiffusionLower.Revision20261203.PreprocessingSineWorstCase
import DiffusionLower.Revision20261203.PreprocessingSineProtocolLaw
import DiffusionLower.Revision20261203.PreprocessingAmbientActualConditional

/-! Appendix A.4 very-small smoothing for the original two-phase
program: iid observations of the selected kind, literal saved state,
absolute pointwise score accuracy and C/t regularity, and genuine
worst-case fresh expected query count. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 650000

variable {r N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

private theorem sine_count_measurable {D Q V O : Type*} [MeasurableSpace D] [MeasurableSpace Q]
    [MeasurableSpace V] [MeasurableSpace O] (A : Algorithm D Q V O) {f : Q → V}
    (hf : Measurable f) : Measurable (A.queryCount f) := by
  classical
  unfold Algorithm.queryCount
  apply Measurable.tsum
  intro n
  exact measurable_const.ite (A.measurableSet_active' hf n) measurable_const

theorem actual_sine_small_smoothing_iid_conditional_lower
    (A : SinePhysicalOffline r N Ω S) (F : SinePhysicalFresh r N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (kind : TrainingKind) (δ : ℝ≥0) (hδ : (0:ℝ)<δ) (hδ1 : (δ:ℝ)≤1)
    {η : ℝ} (hη : 0<η) (hη1 : η≤1) (hD : 10*sinePaperM r η*sqrt δ≤1)
    {P q : ℝ≥0∞} (hP : (N:ℝ≥0∞)+P≤((2:ℝ≥0∞)^r)/4) :
    let k := sinePaperK r η δ
    let I := fun X : SineBooks r k => sinePaperInput hδ hη hη1 X
    let dataLaw := fun X : SineBooks r k =>
      (Measure.pi (fun _ : Fin N => diffusionObservation kind δ (I X).prior)).prod offline
    let o := fun X : SineBooks r k => fun z : PositiveQuery (r+1) => (I X).field z.val.1 z.val.2
    let pre := fun X : SineBooks r k => fun p : PairData (r+1) N × Ω =>
      A.queryCount (o X) p
    let post := fun X : SineBooks r k => fun p : (PairData (r+1) N × Ω) × Λ =>
      F.queryCount (o X) ((p.1.1,A.result (o X) p.1),p.2)
    (∀ X, (∫⁻ p, pre X p ∂dataLaw X)≤P) →
    (∀ X, (∫⁻ p, post X p ∂(dataLaw X).prod fresh)≤q) →
    (∀ X, (∫ p, ambientConditionalLoss false A F fresh (I X) p ∂dataLaw X)≤1/100) →
    ENNReal.ofReal ((k:ℝ)/120)≤q := by
  intro k I dataLaw o pre post hPre hPost hAcc
  let time : Fin N → ℝ := fun _ => sineTrainingTime kind δ
  let E : SineExperiment r k N Ω S := SineExperiment.physicalSineExperiment A time
    (sinePaperH r) (sinePaperT r η) (sineAbsLo η) (sineAbsHi η) (sinePaperM r η) (sinePaperB r η)
  let σ : Measure (SineOfflineSeed r N Ω) :=
    (Measure.pi (fun _ : Fin N => sineNoisyTrainingLatentLaw r)).prod offline
  let _ : IsProbabilityMeasure σ := by unfold σ; infer_instance
  let hh : 0<E.mask := sinePaperH_pos r
  let off := fun p : SineHistory r k N Ω =>
    A.queryCount (E.physicalOracle p.2) (E.datumPhysical p,p.1.2)
  let on := fun p : SineHistory r k N Ω × Λ =>
    F.queryCount (E.physicalOracle p.1.2) ((E.datumPhysical p.1,E.savedPhysical A p.1),p.2)
  let loss := E.physicalTV hh δ A F fresh
  have hLaw (X : SineBooks r k) : σ.map (E.observedSineHistory X)=dataLaw X :=
    E.observedSineHistory_law_iid kind δ (fun _ => rfl) hh X offline
  have hLawF (X : SineBooks r k) :
      (σ.prod fresh).map (Prod.map (E.observedSineHistory X) id)=(dataLaw X).prod fresh :=
    E.observedSineHistory_fresh_law kind δ (fun _ => rfl) hh X offline fresh
  have hO (X : SineBooks r k) : Measurable (o X) := by
    let f : Query (r+1) → Euc (r+1) := fun z => (I X).field z.1 z.2
    have hf : Measurable f := (I X).field_ok.1
    exact hf.comp measurable_subtype_coe
  have hOff (X : SineBooks r k) : (∫⁻ p, off (p,X) ∂σ)≤P := by
    have hM : Measurable (pre X) := sine_count_measurable A (hO X)
    have H := lintegral_map (μ:=σ) hM (E.observedSineHistory_measurable X)
    rw [hLaw X] at H
    change (∫⁻ p, pre X p ∂dataLaw X)=(∫⁻ p, off (p,X) ∂σ) at H
    exact H ▸ hPre X
  have hOn (X : SineBooks r k) : (∫⁻ p : SineOfflineSeed r N Ω × Λ, on ((p.1,X),p.2) ∂(σ.prod fresh))≤q := by
    let run := fun p : (PairData (r+1) N × Ω) × Λ => ((p.1.1,A.result (o X) p.1),p.2)
    have hRun : Measurable run :=
      (((measurable_fst : Measurable (Prod.fst : PairData (r+1) N × Ω → PairData (r+1) N)).prodMk
        (A.measurable_result' (hO X))).comp measurable_fst).prodMk measurable_snd
    have hM : Measurable (post X) := (sine_count_measurable F (hO X)).comp hRun
    have H := lintegral_map (μ:=σ.prod fresh) hM
      ((E.observedSineHistory_measurable X).prodMap (measurable_id (α:=Λ)))
    rw [hLawF X] at H
    change (∫⁻ p, post X p ∂(dataLaw X).prod fresh)=
      (∫⁻ p : SineOfflineSeed r N Ω × Λ, on ((p.1,X),p.2) ∂(σ.prod fresh)) at H
    exact H ▸ hPost X
  have hLoss (X : SineBooks r k) : (∫ p, loss (p,X) ∂σ)≤1/100 := by
    let g := ambientConditionalLoss false A F fresh (I X)
    let _ : IsProbabilityMeasure (dataLaw X) := by
      unfold dataLaw
      infer_instance
    have hGu : Integrable g (dataLaw X) := ambientConditionalLoss_integrable false A F fresh (I X) _
    have hG : AEStronglyMeasurable g (σ.map (E.observedSineHistory X)) :=
      (hLaw X).symm ▸ hGu.aestronglyMeasurable
    have H := integral_map (E.observedSineHistory_measurable X).aemeasurable hG
    rw [hLaw X] at H
    change (∫ p, g p ∂dataLaw X)=(∫ p, loss (p,X) ∂σ) at H
    exact H ▸ hAcc X
  exact actual_sine_per_instance_physical_fresh_lower A F offline fresh time δ hδ hδ1 hη hη1 hD
    hP hOff hOn hLoss

end
end DiffusionLower.Revision20261203
