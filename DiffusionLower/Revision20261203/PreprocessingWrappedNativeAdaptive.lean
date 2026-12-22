import DiffusionLower.Revision20261203.PreprocessingWrappedActualOneRead
import DiffusionLower.Revision20261203.PreprocessingWrappedNativeDataset
import DiffusionLower.Revision20261203.PreprocessingWrappedBookRecognition

/-! The real physical wrapped oracle, true conditional prospective
training data and final recognition test instantiate the adaptive
fresh-cost receiver. This is the seedwise occurrence ledger; TV and
scale calibration are separate. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 700
variable {r m k N : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]
variable {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

omit [Nonempty I] [∀ i : I, Nonempty {j : I // j≠i}] in
theorem wrapped_actual_single_recognition_lifts_to_unseen
    {X : Type*} [MeasurableSpace X] {n : Fin k → ℕ} (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (book : X → WrappedPrivateBook m n) (hBook : Measurable book)
    (c : I → Euc r) (ell R : ℝ) (J : Finset I) (q : Euc (r+m))
    {b : ℝ≥0∞} (hB : ∀ i x, (ν i).map book {p | wrappedPrivatePeriodicHit n ell R p x}≤b) :
    (Measure.pi ν) {z | wrappedPrivateUnseenTest c n ell R J (book ∘ z) q}≤b := by
  let x := physicalBlockSplit r m q
  let Z := {z | wrappedPrivateUnseenTest c n ell R J (book ∘ z) q}
  by_cases H : ∃ i∉J, isolatedLabel c x.1 i
  · obtain ⟨i,hi,hIso⟩ := H
    let f := fun z : I → X => book (z i)
    let E := {p | wrappedPrivatePeriodicHit n ell R p x.2}
    have hSub : Z⊆f ⁻¹' E := by
      intro z hz
      obtain ⟨j,_,hj,hB'⟩ := hz
      have hID : j=i := isolatedLabel_unique c x.1 hj hIso
      subst j
      exact hB'
    refine (measure_mono hSub).trans ?_
    have hf : Measurable f := hBook.comp (measurable_pi_apply i)
    refine (Measure.le_map_apply hf.aemeasurable _).trans ?_
    rw [show f=book ∘ Function.eval i from rfl,←Measure.map_map hBook (measurable_pi_apply i),
      (measurePreserving_eval ν i).map_eq]
    exact hB i x.2
  · have hZ : Z=∅ := eq_empty_iff_forall_notMem.2 (fun z hz => by
      obtain ⟨i,hi,hI,_⟩ := hz
      exact H ⟨i,hi,hI⟩)
    change (Measure.pi ν) Z≤b
    rw [hZ,measure_empty]
    exact zero_le

theorem wrapped_native_adaptive_fresh_fixed_seeds
    (A : Algorithm ((Fin N → Euc (r+m)) × Ω) (WrappedPhysicalQuery r m) (Euc (r+m)) S)
    (F : Algorithm (((Fin N → Euc (r+m)) × S) × Λ) (WrappedPhysicalQuery r m) (Euc (r+m)) (Euc (r+m)))
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v T eps R : ℝ} (hl : 0<ell) (hv : 0<v) (hT : 0<T)
    (μ : Measure (WrappedPrivateBook m n)) [IsProbabilityMeasure μ]
    (ν : I → Measure (WrappedActualBundle r m N n)) [∀ i, IsProbabilityMeasure (ν i)]
    (hProject : ∀ i, (ν i).map Prod.fst=μ)
    (indices : Fin N → I) (ω : Ω) (freshSeed : Λ)
    {rate blind : ℝ≥0∞}
    (hV : ∀ q i, wrappedActualPick c q=some i → 1/2<q.1.1 → q.1.1<2*T →
      μ {p | wrappedPrivateCorrectionVisible c i n ell v q.1.1 eps q.2 p}≤rate)
    (hB : ∀ x, μ {p | wrappedPrivatePeriodicHit n ell R p x}≤blind) :
    let P := Measure.pi ν
    let D : (I → WrappedActualBundle r m N n) → (Fin N → Euc (r+m)) :=
      wrappedSelectProspectiveRows indices
    let oracle := fun p : I → WrappedActualBundle r m N n =>
      wrappedPrivateBookOracle c n ell v T eps Finset.univ (Prod.fst ∘ p)
    let seen : (I → WrappedActualBundle r m N n) → Finset I :=
      fun p => exposedThroughOffline A indices ω (D p) (oracle p) (wrappedActualPick c)
    let seed : (I → WrappedActualBundle r m N n) → (((Fin N → Euc (r+m)) × S) × Λ) :=
      fun p => ((D p,A.result (oracle p) (D p,ω)),freshSeed)
    P {p | wrappedPrivateUnseenTest c n ell R (seen p) (Prod.fst ∘ p) (F.result (oracle p) (seed p))} ≤
      6*rate*(∫⁻ p, F.queryCount (oracle p) (seed p) ∂P)+blind := by
  intro P D oracle seen seed
  let X := WrappedActualBundle r m N n
  let book : X → WrappedPrivateBook m n := Prod.fst
  have hProjection (i : I) : (ν i).map book=μ := hProject i
  let mask := fun J (p : I → X) => wrappedPrivateBookOracle c n ell v T eps J (book ∘ p)
  let test := fun J (p : I → X) => wrappedPrivateUnseenTest c n ell R J (book ∘ p)
  have hBooks : Measurable (fun p : I → X => book ∘ p) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  let G : ((I → X) × WrappedPhysicalQuery r m) → ((I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m) :=
    fun p => (book ∘ p.1,p.2)
  have hG : Measurable G := (hBooks.comp measurable_fst).prodMk measurable_snd
  have hOr (J : Finset I) : Measurable (fun p : (I → X) × WrappedPhysicalQuery r m => mask J p.1 p.2) := by
    change Measurable ((fun x : (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m =>
      wrappedPrivateBookOracle c n ell v T eps J x.1 x.2) ∘ G)
    exact (wrappedPrivateBookOracle_borel c n hn hl hv T eps J).comp hG
  let V : ((I → X) × Euc (r+m)) → ((I → WrappedPrivateBook m n) × Euc (r+m)) :=
    fun p => (book ∘ p.1,p.2)
  have hV' : Measurable V := (hBooks.comp measurable_fst).prodMk measurable_snd
  have hTest (J : Finset I) :
      MeasurableSet {p : (I → X) × Euc (r+m) | test J p.1 p.2} := by
    change MeasurableSet (V ⁻¹' {q : (I → WrappedPrivateBook m n) × Euc (r+m) |
      wrappedPrivateUnseenTest c n ell R J q.1 q.2})
    exact (wrapped_private_unseen_test_joint_borel c n ell R J).preimage hV'
  have hMasked (J : Finset I) (x : I → X) (q : WrappedPhysicalQuery r m) :
      P {y | oracle (keepExposed J x y) q≠mask J x q}≤rate :=
    wrapped_actual_masked_visibility_from_one_book c n hT ν book measurable_fst J x q
      (fun i h hLo hHi => by rw [hProjection i]; exact hV q i h hLo hHi)
  have hb (J : Finset I) (o : Euc (r+m)) : P {y | test J y o}≤blind :=
    wrapped_actual_single_recognition_lifts_to_unseen ν book measurable_fst c ell R J o
      (fun i x => by rw [hProjection i]; exact hB x)
  exact wrapped_fresh_recognition_after_adaptive_bundle_exposure ν A F ω freshSeed indices D
    (wrappedSelectProspectiveRows_measurable indices)
    (fun x y h => wrappedSelectProspectiveRows_stable indices x y h)
    (wrappedActualPick c) (wrapped_actual_pick_measurable_fiber c)
    oracle (hOr Finset.univ)
    (fun x y q h => wrapped_actual_book_oracle_one_read c n ell v T eps Finset.univ
      (book ∘ x) (book ∘ y) q (fun i h' => congrArg book (h i h')))
    mask hOr test hTest
    (fun J x y h q => wrapped_private_unseen_test_depends_only_on_unseen c n ell R
      J (book ∘ x) (book ∘ y) (fun i hi => congrArg book (h i hi)) q)
    hMasked hb

end
end DiffusionLower.Revision20261203
