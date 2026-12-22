import DiffusionLower.CurrentManuscript.SmoothedPriorKernel
import DiffusionLower.CurrentManuscript.PreSmoothingProduct
import DiffusionLower.Revision20261203.PreprocessingOriginalWrappedReceiver

/-! Per-instance original-algorithm guarantees, integrated on the actual
wrapped dataset and complete adaptive saved-state law. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
noncomputable section
set_option maxHeartbeats 3500000

variable {r m da k N : ℕ} {I Ω Λ S : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  [∀ i : I, Nonempty {j : I // j≠i}]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Ω]
  [MeasurableSpace Λ] [MeasurableSpace S]

theorem current_wrapped_shifted_receiver (A : OriginalPrep (r+m) N Ω S) (F : OriginalFresh (r+m) N S Λ)
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v T eps esc C α : ℝ} (hl : 0<ell) (hv : 0<v)
    (μ : Measure (WrappedPrivateBook m n)) [IsProbabilityMeasure μ]
    (off : Measure Ω) [IsProbabilityMeasure off] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (P q : ℝ≥0∞)
    (well : OriginalPaddableUnitInput (r+m) da esc → Prop)
    (hAdmit : ∀ᵐ b ∂Measure.pi (fun _ : I => μ), ∃ M : OriginalPaddableUnitInput (r+m) da esc,
      M∈originalPaddableUnitClass (r+m) da esc C ∧ well M ∧
      M.prior=smoothed (wrappedPrivateTruePrior c n ell v b) 1 ∧
      M.positiveOracle=(fun q : ProductPositiveQuery (r+m) => wrappedPrivateBookOracle c n ell v T eps Finset.univ b (productOneShift q)) ∘
        positiveQueryProduct (r+m))
    (HG : OriginalPaddedWitnessGuarantees (r+m) da esc C well A F .clean off fresh α P q) :
    let κ := fun i => wrappedPrivateActualRows (m:=m) (N:=N) c n hn hl hv (fun _ => TrainingKind.endpoint) (fun _ => 1) i
    let η := (Measure.pi (fun i => μ ⊗ₘ κ i)).prod ((originalWrappedSelectorLaw I N).prod off)
    let oracle : WrappedNativeBookArray I m n → ProductPositiveQuery (r+m) → Euc (r+m) :=
      fun b q => wrappedPrivateBookOracle c n ell v T eps Finset.univ b (productOneShift q)
    let observe : OriginalWrappedHistory I Ω r m N n → _ := originalWrappedHistoryObserve
    let offCount := fun p => productFamilyOffCost A oracle (observe p)
    let count := fun p : OriginalWrappedHistory I Ω r m N n × Λ =>
      productFamilyFreshCost A F oracle (observe p.1,p.2)
    let TV := fun p =>
      let tar := smoothed (wrappedPrivateTruePrior c n ell v (observe p).1) 2
      let draw := fresh.map (fun l => productFamilyFreshOut A F oracle (observe p,l))
      sSup {z : ℝ | ∃ B : Set (Euc (r+m)), MeasurableSet B ∧ z=|tar.real B-draw.real B|}
    (∫⁻ x, offCount x ∂η)≤P ∧ (∫⁻ x, count x ∂η.prod fresh)≤q ∧
      Integrable TV η ∧ (∫ x, TV x ∂η)≤α := by
  intro κ η oracle observe offCount count TV
  let ν := Measure.pi (fun _ : I => μ)
  let K := originalWrappedObservedKernel (m:=m) (N:=N) c n hn hl hv .endpoint off
  let prior := kernelOneSmoothing (originalWrappedPriorKernel (m:=m) c n hn hl hv)
  let _ : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure η := inferInstance
  have hObs : Measurable observe := originalWrappedHistoryObserve_measurable
  have hMap : η.map observe=ν ⊗ₘ K :=
    originalWrappedHistory_pushforward c n hn hl hv .endpoint off μ
  have hOracle : Measurable (fun x : WrappedNativeBookArray I m n × ProductPositiveQuery (r+m) =>
      oracle x.1 x.2) := by
    let a : WrappedNativeBookArray I m n × ProductPositiveQuery (r+m) → Euc (r+m) :=
      fun x => wrappedPrivateBookOracle c n ell v T eps Finset.univ x.1 x.2
    let g : WrappedNativeBookArray I m n × ProductPositiveQuery (r+m) →
        WrappedNativeBookArray I m n × ProductPositiveQuery (r+m) :=
      fun x => (x.1,productOneShift x.2)
    have ha : Measurable a := wrappedPrivateBookOracle_borel c n hn hl hv T eps Finset.univ
    have hg : Measurable g := measurable_fst.prodMk (productOneShift_measurable.comp measurable_snd)
    change Measurable (a ∘ g)
    exact ha.comp hg
  have hK (b : WrappedNativeBookArray I m n) : K b=originalTrainingLaw .clean 1 (prior b) off := by
    rw [kernelOneSmoothing_apply,originalWrappedPriorKernel_apply]
    exact originalWrappedObservedKernel_apply c n hn hl hv .endpoint off b
  have hAdmit' : ∀ᵐ b ∂ν, ∃ M : OriginalPaddableUnitInput (r+m) da esc,
      M∈originalPaddableUnitClass (r+m) da esc C ∧ well M ∧
      M.prior=prior b ∧ M.positiveOracle=oracle b ∘ positiveQueryProduct (r+m) := by
    filter_upwards [hAdmit] with b h
    rwa [kernelOneSmoothing_apply,originalWrappedPriorKernel_apply]
  obtain ⟨hOff,hOn,_,hAcc⟩ :=
    productFamily_average_from_real_padded_instances A F .clean off fresh ν K prior
      oracle hOracle hK well hAdmit' P q HG
  have hh := productFamily_average_over_latent_history A F fresh η observe hObs ν K hMap
    prior oracle hOracle P q α hOff hOn hAcc
  have hTV : TV=productFamilyTV A F oracle hOracle prior fresh ∘ observe := by
    funext p
    unfold TV Function.comp productFamilyTV totalVariationDistance
    let _ := wrapped_private_true_prior_probability c n hn hl hv (observe p).1
    rw [productFamilyTarget_apply,kernelOneSmoothing_apply,originalWrappedPriorKernel_apply,
      smoothed_smoothed _ zero_le_one zero_le_one]
    norm_num
    rfl
  rw [hTV]
  exact hh

end
end DiffusionLower.CurrentManuscript
