import DiffusionLower.Revision20261203.PreprocessingOriginalWrappedObservation

/-! Per-instance original-algorithm guarantees, integrated on the actual
wrapped dataset and complete adaptive saved-state law. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3500000

variable {r m da k N : ℕ} {I Ω Λ S : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  [∀ i : I, Nonempty {j : I // j≠i}]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Ω]
  [MeasurableSpace Λ] [MeasurableSpace S]

abbrev OriginalWrappedHistory (I Ω : Type*) (r m N : ℕ) {k : ℕ} (n : Fin k → ℕ) :=
  (I → WrappedActualBundle r m N n) × ((Fin N → I) × Ω)

def originalWrappedHistoryObserve {n : Fin k → ℕ} (p : OriginalWrappedHistory I Ω r m N n) :
    ProductFamilyHistory (r+m) N (WrappedNativeBookArray I m n) Ω :=
  (Prod.fst ∘ p.1,(wrappedSelectProspectiveRows p.2.1 p.1,p.2.2))

omit [Nonempty I] [DecidableEq I] [∀ i : I, Nonempty {j : I // j≠i}] in
theorem originalWrappedHistoryObserve_measurable {n : Fin k → ℕ} :
    Measurable (originalWrappedHistoryObserve (I:=I) (Ω:=Ω) (r:=r) (m:=m) (N:=N) (n:=n)) := by
  let H := OriginalWrappedHistory I Ω r m N n
  let B : H → WrappedNativeBookArray I m n := fun p => Prod.fst ∘ p.1
  let R : H → WrappedNativeRows I r m N := fun p => Prod.snd ∘ p.1
  have hB : Measurable B := Measurable.of_eval (fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  have hR : Measurable R := Measurable.of_eval (fun i =>
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
  exact hB.prodMk (originalWrappedObserve_measurable.comp (hR.prodMk measurable_snd))

theorem originalWrappedReceiver (A : OriginalPrep (r+m) N Ω S) (F : OriginalFresh (r+m) N S Λ)
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v T eps esc C α : ℝ} (hl : 0<ell) (hv : 0<v)
    (kind : TrainingKind) (μ : Measure (WrappedPrivateBook m n)) [IsProbabilityMeasure μ]
    (off : Measure Ω) [IsProbabilityMeasure off] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (P q : ℝ≥0∞)
    (well : OriginalPaddableUnitInput (r+m) da esc → Prop)
    (hAdmit : ∀ᵐ b ∂Measure.pi (fun _ : I => μ), ∃ M : OriginalPaddableUnitInput (r+m) da esc,
      M∈originalPaddableUnitClass (r+m) da esc C ∧ well M ∧
      M.prior=wrappedPrivateTruePrior c n ell v b ∧
      M.positiveOracle=(wrappedPrivateBookOracle c n ell v T eps Finset.univ b) ∘
        positiveQueryProduct (r+m))
    (HG : OriginalPaddedWitnessGuarantees (r+m) da esc C well A F kind off fresh α P q) :
    let κ := fun i => wrappedPrivateActualRows (m:=m) (N:=N) c n hn hl hv (fun _ => kind) (fun _ => 1) i
    let η := (Measure.pi (fun i => μ ⊗ₘ κ i)).prod ((originalWrappedSelectorLaw I N).prod off)
    let oracle : WrappedNativeBookArray I m n → ProductPositiveQuery (r+m) → Euc (r+m) :=
      wrappedPrivateBookOracle c n ell v T eps Finset.univ
    let observe : OriginalWrappedHistory I Ω r m N n → _ := originalWrappedHistoryObserve
    let offCount := fun p => productFamilyOffCost A oracle (observe p)
    let count := fun p : OriginalWrappedHistory I Ω r m N n × Λ =>
      productFamilyFreshCost A F oracle (observe p.1,p.2)
    let TV := fun p =>
      let tar := smoothed (wrappedPrivateTruePrior c n ell v (observe p).1) 1
      let draw := fresh.map (fun l => productFamilyFreshOut A F oracle (observe p,l))
      sSup {z : ℝ | ∃ B : Set (Euc (r+m)), MeasurableSet B ∧ z=|tar.real B-draw.real B|}
    (∫⁻ x, offCount x ∂η)≤P ∧ (∫⁻ x, count x ∂η.prod fresh)≤q ∧
      Integrable TV η ∧ (∫ x, TV x ∂η)≤α := by
  intro κ η oracle observe offCount count TV
  let ν := Measure.pi (fun _ : I => μ)
  let K := originalWrappedObservedKernel (m:=m) (N:=N) c n hn hl hv kind off
  let prior := originalWrappedPriorKernel (m:=m) c n hn hl hv
  let _ : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure η := inferInstance
  have hObs : Measurable observe := originalWrappedHistoryObserve_measurable
  have hMap : η.map observe=ν ⊗ₘ K :=
    originalWrappedHistory_pushforward c n hn hl hv kind off μ
  have hOracle : Measurable (fun x : WrappedNativeBookArray I m n × ProductPositiveQuery (r+m) =>
      oracle x.1 x.2) :=
    wrappedPrivateBookOracle_borel c n hn hl hv T eps Finset.univ
  have hK (b : WrappedNativeBookArray I m n) : K b=originalTrainingLaw kind 1 (prior b) off := by
    rw [originalWrappedPriorKernel_apply]
    exact originalWrappedObservedKernel_apply c n hn hl hv kind off b
  have hAdmit' : ∀ᵐ b ∂ν, ∃ M : OriginalPaddableUnitInput (r+m) da esc,
      M∈originalPaddableUnitClass (r+m) da esc C ∧ well M ∧
      M.prior=prior b ∧ M.positiveOracle=oracle b ∘ positiveQueryProduct (r+m) := by
    filter_upwards [hAdmit] with b h
    rwa [originalWrappedPriorKernel_apply]
  obtain ⟨hOff,hOn,_,hAcc⟩ :=
    productFamily_average_from_real_padded_instances A F kind off fresh ν K prior
      oracle hOracle hK well hAdmit' P q HG
  have hh := productFamily_average_over_latent_history A F fresh η observe hObs ν K hMap
    prior oracle hOracle P q α hOff hOn hAcc
  have hTV : TV=productFamilyTV A F oracle hOracle prior fresh ∘ observe := by
    funext p
    unfold TV Function.comp productFamilyTV totalVariationDistance
    rw [productFamilyTarget_apply,originalWrappedPriorKernel_apply]; rfl
  rw [hTV]
  exact hh

end
end DiffusionLower.Revision20261203
