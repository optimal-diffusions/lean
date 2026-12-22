import DiffusionLower.Revision20261203.PreprocessingWrappedNativeAdaptive
import DiffusionLower.Revision20261203.PreprocessingConditionalFreshAverage

/-! Integrate the strict, literal seedwise result on independent
generating labels, preprocessing seeds and fresh seeds, keeping the
physical conditional output kernel at every saved history. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 5000000
variable {r m k N : ℕ} {I Ω Λ S : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]
variable [MeasurableSpace I] [MeasurableSingletonClass I]
variable [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

omit [Nonempty I] [∀ i : I, Nonempty {j : I // j≠i}] in
private theorem wrapped_swap_exposed_cells {X D Q R : Type*}
    [MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace Q] [MeasurableSpace R]
    (A : Algorithm (D × Ω) Q R S)
    (data : (I → X) × ((Fin N → I) × Ω) → D) (hD : Measurable data)
    (oracle : (I → X) → Q → R)
    (hOracle : Measurable (fun p : (I → X) × Q => oracle p.1 p.2))
    (pick : Q → Option I) (hPick : ∀ i, MeasurableSet {q | pick q=some i}) (J : Finset I) :
    MeasurableSet {p : (I → X) × ((Fin N → I) × Ω) |
      exposedThroughOffline A p.2.1 p.2.2 (data p) (oracle p.1) pick=J} := by
  let W := (Fin N → I) × Ω
  let X' := I → X
  let d : W × X' → D := data ∘ Prod.swap
  let j : W → Fin N → I := Prod.fst
  have hj (u : Fin N) : Measurable (fun w => j w u) :=
    (measurable_pi_apply u).comp measurable_fst
  let E : Set (W × X') := {p | exposedThroughOffline A (j p.1) p.1.2 (d p) (oracle p.2) pick=J}
  have hE : MeasurableSet E := joint_exposed_history_cells A d (hD.comp measurable_swap)
    j hj Prod.snd measurable_snd oracle hOracle pick hPick J
  change MeasurableSet ((Prod.swap : X' × W → W × X') ⁻¹' E)
  exact hE.preimage measurable_swap

theorem wrapped_native_adaptive_conditional_recognition_average
    (A : Algorithm ((Fin N → Euc (r+m)) × Ω) (WrappedPhysicalQuery r m) (Euc (r+m)) S)
    (F : Algorithm (((Fin N → Euc (r+m)) × S) × Λ) (WrappedPhysicalQuery r m) (Euc (r+m)) (Euc (r+m)))
    (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v T eps R : ℝ} (hl : 0<ell) (hv : 0<v) (hT : 0<T)
    (μ : Measure (WrappedPrivateBook m n)) [IsProbabilityMeasure μ]
    (ν : I → Measure (WrappedActualBundle r m N n)) [∀ i, IsProbabilityMeasure (ν i)]
    (hProject : ∀ i, (ν i).map Prod.fst=μ)
    (selectors : Measure (Fin N → I)) [IsProbabilityMeasure selectors]
    (pre : Measure Ω) [IsProbabilityMeasure pre] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    {rate blind : ℝ≥0∞}
    (hV : ∀ q i, wrappedActualPick c q=some i → 1/2<q.1.1 → q.1.1<2*T →
      μ {p | wrappedPrivateCorrectionVisible c i n ell v q.1.1 eps q.2 p}≤rate)
    (hB : ∀ x, μ {p | wrappedPrivatePeriodicHit n ell R p x}≤blind) :
    let P := Measure.pi ν
    let σ := selectors.prod pre
    let X := I → WrappedActualBundle r m N n
    let H := X × ((Fin N → I) × Ω)
    let data : H → (Fin N → Euc (r+m)) := fun p => wrappedSelectProspectiveRows p.2.1 p.1
    let oracle : X → WrappedPhysicalQuery r m → Euc (r+m) := fun b =>
      wrappedPrivateBookOracle c n ell v T eps Finset.univ (Prod.fst ∘ b)
    let seen : H → Finset I := fun p =>
      exposedThroughOffline A p.2.1 p.2.2 (data p) (oracle p.1) (wrappedActualPick c)
    let seed : H → ((Fin N → Euc (r+m)) × S) := fun p =>
      (data p,A.result (oracle p.1) (data p,p.2.2))
    let out : H × Λ → Euc (r+m) := fun p => F.result (oracle p.1.1) (seed p.1,p.2)
    let count : H × Λ → ℝ≥0∞ := fun p => F.queryCount (oracle p.1.1) (seed p.1,p.2)
    let test : H → Set (Euc (r+m)) := fun p =>
      {x | wrappedPrivateUnseenTest c n ell R (seen p) (Prod.fst ∘ p.1) x}
    (∫⁻ p, (fresh.map (fun l => out (p,l))) (test p) ∂P.prod σ) ≤
      6*rate*(∫⁻ p, count p ∂(P.prod σ).prod fresh)+blind := by
  intro P σ X H data oracle seen seed out count test
  let _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure σ := inferInstanceAs (IsProbabilityMeasure (selectors.prod pre))
  have hD : Measurable data := by
    apply Measurable.of_eval
    intro j
    have hCoord (i : I) : Measurable (fun p : H => (p.1 i).2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
    have hSel : Measurable (fun p : H => p.2.1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    intro E hE
    have eq : (fun p : H => data p j) ⁻¹' E =
        ⋃ i : I, {p : H | p.2.1 j=i} ∩ (fun p : H => (p.1 i).2 j) ⁻¹' E := by
      ext p
      simp only [data,wrappedSelectProspectiveRows,mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun h => ⟨p.2.1 j,rfl,h⟩,fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩
    rw [eq]
    exact MeasurableSet.iUnion (fun i => ((measurableSet_singleton i).preimage hSel).inter (hE.preimage (hCoord i)))
  have hBook : Measurable (fun p : X => Prod.fst ∘ p) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
  let G : X × WrappedPhysicalQuery r m → (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m :=
    fun p => (Prod.fst ∘ p.1,p.2)
  have hG : Measurable G := (hBook.comp measurable_fst).prodMk measurable_snd
  have hOracle : Measurable (fun p : X × WrappedPhysicalQuery r m => oracle p.1 p.2) := by
    change Measurable ((fun p : (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m =>
      wrappedPrivateBookOracle c n ell v T eps Finset.univ p.1 p.2) ∘ G)
    exact (wrappedPrivateBookOracle_borel c n hn hl hv T eps Finset.univ).comp hG
  let preInput : H → X × ((Fin N → Euc (r+m)) × Ω) :=
    fun p => (p.1,(data p,p.2.2))
  have hI : Measurable preInput :=
    measurable_fst.prodMk (hD.prodMk (measurable_snd.comp measurable_snd))
  let o₀ : X × ((Fin N → Euc (r+m)) × Ω) → S := fun p => A.result (oracle p.1) p.2
  have ho₀ : Measurable o₀ := A.measurable_result hOracle
  have hSeed : Measurable seed := by
    change Measurable (fun p : H => (data p,(o₀ ∘ preInput) p))
    exact hD.prodMk (ho₀.comp hI)
  let freshInput : H × Λ → X × (((Fin N → Euc (r+m)) × S) × Λ) :=
    fun p => (p.1.1,(seed p.1,p.2))
  have hQ : Measurable freshInput :=
    (measurable_fst.comp measurable_fst).prodMk ((hSeed.comp measurable_fst).prodMk measurable_snd)
  let o₁ : X × (((Fin N → Euc (r+m)) × S) × Λ) → Euc (r+m) :=
    fun p => F.result (oracle p.1) p.2
  have ho₁ : Measurable o₁ := F.measurable_result hOracle
  have hOut : Measurable out := by
    change Measurable (o₁ ∘ freshInput)
    exact ho₁.comp hQ
  let o₂ : X × (((Fin N → Euc (r+m)) × S) × Λ) → ℝ≥0∞ :=
    fun p => F.queryCount (oracle p.1) p.2
  have ho₂ : Measurable o₂ := measurable_family_query_count F oracle hOracle
  have hCount : Measurable count := by
    change Measurable (o₂ ∘ freshInput)
    exact ho₂.comp hQ
  have hHist (J : Finset I) : MeasurableSet {p : H | seen p=J} := by
    exact wrapped_swap_exposed_cells A data hD oracle hOracle
      (wrappedActualPick c) (wrapped_actual_pick_measurable_fiber c) J
  let V : H × Euc (r+m) → (I → WrappedPrivateBook m n) × Euc (r+m) :=
    fun p => (Prod.fst ∘ p.1.1,p.2)
  have hM : Measurable V := (hBook.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hTest : MeasurableSet {p : H × Euc (r+m) | p.2∈test p.1} := by
    let U := fun J : Finset I => {q : (I → WrappedPrivateBook m n) × Euc (r+m) |
      wrappedPrivateUnseenTest c n ell R J q.1 q.2}
    have H : {p : H × Euc (r+m) | p.2∈test p.1} =
        ⋃ J : Finset I, ((Prod.fst : H × Euc (r+m) → H) ⁻¹' {p : H | seen p=J}) ∩ V ⁻¹' U J := by
      ext p
      simp only [test,mem_ofPred_eq,mem_iUnion,mem_preimage,mem_inter_iff,U,V]
      exact ⟨fun h => ⟨seen p.1,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [H]
    exact MeasurableSet.iUnion (fun J =>
      ((hHist J).preimage measurable_fst).inter ((wrapped_private_unseen_test_joint_borel c n ell R J).preimage hM))
  apply true_conditional_average_from_fixed_seeds P σ fresh out hOut test hTest count hCount (6*rate) blind
  intro w
  exact wrapped_native_adaptive_fresh_fixed_seeds A F c n hn hl hv hT μ ν hProject
    w.1.1 w.1.2 w.2 hV hB

end
end DiffusionLower.Revision20261203
