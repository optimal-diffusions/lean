import DiffusionLower.Revision20261203.PreprocessingOriginalPointwiseGuarantees
import DiffusionLower.CurrentManuscript.PaddableAllTime

/-! Exact original pointwise subclasses survive the already checked program and law transport. -/

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
noncomputable section
set_option maxHeartbeats 2700000

variable {m p d N : ℕ} {esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

private theorem originalPadCount_measurable {Q R D O : Type*}
    [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace D] [MeasurableSpace O]
    (A : Algorithm D Q R O) {f : Q → R} (hf : Measurable f) :
    Measurable (A.queryCount f) := by
  classical
  apply Measurable.tsum
  intro i
  exact Measurable.ite (A.measurableSet_active' hf i) measurable_const measurable_const

def CurrentPaddablePromise (a d : ℕ) (esc K : ℝ) (I : OriginalPaddableUnitInput a d esc) : Prop :=
  (∀t,0<t → ∀x,sqrt t*‖I.field t x-exactScore I.prior t x‖≤esc) ∧
  ∀t,0<t → ∀x y,
    ‖exactScore I.prior t x-exactScore I.prior t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖ ∧
    ‖I.field t x-I.field t y‖≤(t⁻¹+K*d/t^2)*‖x-y‖

theorem originalPadUnit_current_guarantees (hm : 0<m)
    (A : OriginalPrep (m+p) N Ω S) (F : OriginalFresh (m+p) N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    {K α : ℝ} (hEsc : 0≤esc) (hK : 0≤K) (P q : ℝ≥0∞)
    (𝒮 : Set (Input (m+p) ((m+p:ℕ):ℝ) 1 esc))
    (hClass : allTimePointwiseBothScoresClass (m+p) ((m+p:ℕ):ℝ) 1 esc (1+K) ⊆ 𝒮)
    (hOff : ∀ J∈𝒮,(∫⁻x,A.queryCount J.positiveOracle x ∂originalTrainingLaw kind 1 J.prior offline)≤P)
    (hFresh : ∀ J∈𝒮,(∫⁻x,originalFreshCost A F J.positiveOracle x
      ∂(originalTrainingLaw kind 1 J.prior offline).prod fresh)≤q)
    (hLoss : ∀ J∈𝒮,(∫x,ambientConditionalLoss false A F fresh J x
      ∂originalTrainingLaw kind 1 J.prior offline)≤α) :
    OriginalPaddedWitnessGuarantees m (m+p) esc (1+K)
      (CurrentPaddablePromise m (m+p) esc K) (originalPadNativePrep A) (originalPadNativeFresh F)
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
  · intro I _hI hPt
    let J := originalPadUnitInput hm I
    have hJ := hClass (originalPadUnitInput_allTimeBoth hm I hEsc hK hPt.1 hPt.2)
    let l : Λ := Classical.choice (nonempty_of_isProbabilityMeasure fresh)
    have hEq (u : PairData m N × (PairData p N × Ω)) :
        AP.queryCount I.positiveOracle u=A.queryCount J.positiveOracle (e u) :=
      (originalPad_counts_and_output hm I A F u l).2.1
    change (∫⁻ x, AP.queryCount I.positiveOracle x ∂originalTrainingLaw kind 1 I.prior off)≤P
    simp_rw [hEq]
    rw [← lintegral_map (originalPadCount_measurable A (hOracle I)) he,hLaw I]
    exact hOff J hJ
  · intro I _hI hPt
    let J := originalPadUnitInput hm I
    have hJ := hClass (originalPadUnitInput_allTimeBoth hm I hEsc hK hPt.1 hPt.2)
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
    exact hFresh J hJ
  · intro I _hI hPt
    let J := originalPadUnitInput hm I
    have hJ := hClass (originalPadUnitInput_allTimeBoth hm I hEsc hK hPt.1 hPt.2)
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
    exact hLoss J hJ

end
end DiffusionLower.CurrentManuscript
