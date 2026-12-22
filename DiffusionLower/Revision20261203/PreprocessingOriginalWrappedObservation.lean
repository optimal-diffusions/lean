import DiffusionLower.Revision20261203.PreprocessingProductFamilySelectors
import DiffusionLower.Revision20261203.PreprocessingWrappedNativeTarget

/-! The actual iid unit-terminal observed law in the wrapped proof.
This file joins the checked prospective-row model to the original
protocol without handing out the selected labels or books. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3000000

variable {r m k N : ℕ} {I Ω : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  [∀ i : I, Nonempty {j : I // j≠i}]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace Ω]

abbrev WrappedNativeBookArray (I : Type*) (m : ℕ) {k : ℕ} (n : Fin k → ℕ) :=
  I → WrappedPrivateBook m n
abbrev WrappedNativeRows (I : Type*) (r m N : ℕ) := I → PairData (r+m) N

def originalWrappedSelectorLaw (I : Type*) (N : ℕ) [Fintype I] [MeasurableSpace I] :
    Measure (Fin N → I) :=
  finiteWeightedSelector (uniformIndependentDesignWeights I N)

instance originalWrappedSelectorLaw_probability (I : Type*) (N : ℕ)
    [Fintype I] [Nonempty I] [MeasurableSpace I] :
    IsProbabilityMeasure (originalWrappedSelectorLaw I N) :=
  finiteWeightedSelector_probability _ (uniformIndependentDesignWeights_total I N)

def originalWrappedSelect (p : WrappedNativeRows I r m N × (Fin N → I)) : PairData (r+m) N :=
  fun j => p.1 (p.2 j) j

omit [Nonempty I] [DecidableEq I] [∀ i : I, Nonempty {j : I // j≠i}] in
theorem originalWrappedSelect_measurable : Measurable (originalWrappedSelect (I:=I) (r:=r) (m:=m) (N:=N)) := by
  apply Measurable.of_eval
  intro j T hT
  let H := WrappedNativeRows I r m N × (Fin N → I)
  have hF (i : I) : Measurable (fun p : H => p.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  have hJ : Measurable (fun p : H => p.2 j) := (measurable_pi_apply j).comp measurable_snd
  have hE : (fun p : H => originalWrappedSelect p j) ⁻¹' T=
      ⋃ i : I, {p : H | p.2 j=i} ∩ (fun p : H => p.1 i j) ⁻¹' T := by
    ext p
    simp only [originalWrappedSelect,mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h => ⟨p.2 j,rfl,h⟩,fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
  rw [hE]
  exact MeasurableSet.iUnion (fun i => ((measurableSet_singleton i).preimage hJ).inter (hT.preimage (hF i)))

def originalWrappedObserve (p : WrappedNativeRows I r m N × ((Fin N → I) × Ω)) :
    PairData (r+m) N × Ω :=
  (originalWrappedSelect (p.1,p.2.1),p.2.2)

omit [Nonempty I] [DecidableEq I] [∀ i : I, Nonempty {j : I // j≠i}] in
theorem originalWrappedObserve_measurable :
    Measurable (originalWrappedObserve (I:=I) (r:=r) (m:=m) (N:=N) (Ω:=Ω)) :=
  ((originalWrappedSelect_measurable (I:=I) (r:=r) (m:=m) (N:=N)).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)

def originalWrappedRowsKernel (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (kind : TrainingKind) :
    Kernel (WrappedNativeBookArray I m n) (WrappedNativeRows I r m N) :=
  wrappedProductBookKernel (fun i => wrappedPrivateActualRows (N:=N) c n hn hl hv (fun _ => kind) (fun _ => 1) i)

instance originalWrappedRowsKernel_markov (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (kind : TrainingKind) :
    IsMarkovKernel (originalWrappedRowsKernel (m:=m) (N:=N) c n hn hl hv kind) := by
  unfold originalWrappedRowsKernel
  infer_instance

def originalWrappedObservedKernel (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (kind : TrainingKind) (off : Measure Ω) :
    Kernel (WrappedNativeBookArray I m n) (PairData (r+m) N × Ω) :=
  ((originalWrappedRowsKernel c n hn hl hv kind) ×ₖ
    Kernel.const _ ((originalWrappedSelectorLaw I N).prod off)).map originalWrappedObserve

instance originalWrappedObservedKernel_markov (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (kind : TrainingKind) (off : Measure Ω) [IsProbabilityMeasure off] :
    IsMarkovKernel (originalWrappedObservedKernel (m:=m) (N:=N) c n hn hl hv kind off) := by
  refine ⟨fun b => ?_⟩
  unfold originalWrappedObservedKernel
  rw [Kernel.map_apply _ originalWrappedObserve_measurable]
  exact (Measure.isProbabilityMeasure_map_iff originalWrappedObserve_measurable.aemeasurable).2 inferInstance

theorem originalWrappedObservedKernel_apply (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (kind : TrainingKind) (off : Measure Ω) [IsProbabilityMeasure off]
    (b : WrappedNativeBookArray I m n) :
    originalWrappedObservedKernel (m:=m) (N:=N) c n hn hl hv kind off b=
      originalTrainingLaw kind 1 (wrappedPrivateTruePrior c n ell v b) off := by
  let κ := fun i => wrappedPrivateActualRows (m:=m) (N:=N) c n hn hl hv (fun _ => kind) (fun _ => 1) i
  let ν := Measure.pi (fun i => κ i (b i))
  let _ : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  have h0 := finiteWeightedSelector_map_rows_and_seed ν (uniformIndependentDesignWeights I N)
    (uniformIndependentDesignWeights_total I N) (originalWrappedSelect (I:=I) (r:=r) (m:=m) (N:=N))
    originalWrappedSelect_measurable off
  have hD := wrapped_actual_dataset_given_all_books_after_forgetting_selectors (N:=N)
    c n hn hl hv (fun _ => kind) (fun _ => 1) b
  unfold originalWrappedObservedKernel
  rw [Kernel.map_apply _ originalWrappedObserve_measurable,Kernel.prod_apply,Kernel.const_apply]
  change (ν.prod ((originalWrappedSelectorLaw I N).prod off)).map originalWrappedObserve=_
  rw [show (ν.prod ((originalWrappedSelectorLaw I N).prod off)).map originalWrappedObserve=
    (∑ j : Fin N → I, (∏ _l : Fin N, (Fintype.card I:ℝ≥0∞)⁻¹) •
      (ν.map (fun rows l => rows (j l) l))).prod off from h0]
  exact congrArg (fun X => X.prod off) hD

theorem originalWrappedHistory_pushforward (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (kind : TrainingKind)
    (off : Measure Ω) [IsProbabilityMeasure off]
    (μ : Measure (WrappedPrivateBook m n)) [IsProbabilityMeasure μ] :
    let κ := fun i => wrappedPrivateActualRows (m:=m) (N:=N) c n hn hl hv (fun _ => kind) (fun _ => 1) i
    let ν := Measure.pi (fun i => μ ⊗ₘ κ i)
    let σ := (originalWrappedSelectorLaw I N).prod off
    let observe := fun p : (I → WrappedActualBundle r m N n) × ((Fin N → I) × Ω) =>
      ((Prod.fst ∘ p.1),(wrappedSelectProspectiveRows p.2.1 p.1,p.2.2))
    (ν.prod σ).map observe=
      (Measure.pi (fun _ : I => μ)) ⊗ₘ originalWrappedObservedKernel (m:=m) (N:=N) c n hn hl hv kind off := by
  intro κ ν σ observe
  let P := Measure.pi (fun _ : I => μ)
  let L := originalWrappedRowsKernel (m:=m) (N:=N) c n hn hl hv kind
  let G : WrappedNativeBookArray I m n × WrappedNativeRows I r m N ≃ᵐ (I → WrappedActualBundle r m N n) :=
    (MeasurableEquiv.arrowProdEquivProdArrow (WrappedPrivateBook m n) (PairData (r+m) N) I).symm
  have hν : ν=(P ⊗ₘ L).map G :=
    (wrapped_bundle_product_eq_exact_conditional_book_and_rows (fun _ => μ) κ).symm
  exact productFamily_group_actual_observation_law P L σ G ν hν
    originalWrappedObserve originalWrappedObserve_measurable

def originalWrappedPriorKernel (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) :
    Kernel (WrappedNativeBookArray I m n) (Euc (r+m)) := by
  let B := WrappedNativeBookArray I m n
  let A := fun (b : B) i => wrappedPrivateActualGate c n i (b i)
  let M := fun (b : B) i => wrappedPrivateActualCloud n ell v (b i)
  let base := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  have hA (i : I) : Measurable (fun p : B × Euc r => A p.1 i p.2) := by
    let f : B × Euc r → WrappedPrivateBook m n × Euc r := fun p => (p.1 i,p.2)
    have hf : Measurable f := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact (wrappedPrivateActualGate_measurable c n i).comp hf
  have hM (i : I) : Measurable (fun b : B => M b i) :=
    (wrappedPrivateCloud_measurable n ell v).comp (measurable_pi_apply i)
  have hp (b : B) (i : I) : IsProbabilityMeasure (M b i) :=
    wrapped_cloud_probability hl hv (hn (b i).1) (b i).2.2
  exact wrappedNativeAmbientPriorKernel c A hA (fun _ _ _ => wrappedCloudActivation_properties.2.2.2.1 _)
    M hp hM base

omit [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem originalWrappedPriorKernel_apply (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (b : WrappedNativeBookArray I m n) :
    originalWrappedPriorKernel c n hn hl hv b=wrappedPrivateTruePrior c n ell v b := rfl

instance originalWrappedPriorKernel_markov (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) : IsMarkovKernel (originalWrappedPriorKernel (m:=m) c n hn hl hv) := by
  refine ⟨fun b => ?_⟩
  rw [originalWrappedPriorKernel_apply]
  exact wrapped_private_true_prior_probability c n hn hl hv b

end
end DiffusionLower.Revision20261203
