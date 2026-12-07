import SqrtDiffusion.Algorithm.NovemberGridSeededRows
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Unnormalized exact starts for a predictor called at a given grid
site and selector level. The site marginal is dominated by the channel
law and the selected start is thinned by its actual kernel propensity. -/

open MeasureTheory ProbabilityTheory Set Finset Preorder
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A Ξ V : Type u}
  [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] [MeasurableSpace V]

def liveArrival (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (n : ℕ) (s : Site N) : Set (Sample N Z Ξ) :=
  {v | ∃ i < n, siteRun D pad v i = s ∧ s.val < N}

theorem measurableSet_liveArrival (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (hD : Measurable D) (n : ℕ) (s : Site N) :
    MeasurableSet (liveArrival D pad n s) := by
  by_cases hs : s.val < N
  · have he : liveArrival D pad n s =
        ⋃ i : Fin n, (fun v => siteRun D pad v i.val) ⁻¹' {s} := by
      ext v
      simp only [liveArrival, mem_ofPred_eq, hs, and_true, mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      (MeasurableSet.singleton s).preimage (measurable_siteRun D pad hD i.val)
  · simp [liveArrival, hs]

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem live_siteRun_unique (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (v : Sample N Z Ξ) {i k : ℕ} {s : Site N} (hs : s.val < N)
    (hi : siteRun D pad v i = s) (hk : siteRun D pad v k = s) : i = k := by
  have no_later (a b : ℕ) (hab : a < b)
      (ha : siteRun D pad v a = s) (hb : siteRun D pad v b = s) : False := by
    have hp := progress_site (siteRun D pad v a)
      (drawAt D pad v a (siteRun D pad v a)).1
    change min N ((siteRun D pad v a).val + 1) ≤ (siteRun D pad v (a+1)).val at hp
    have hm := siteRun_mono D pad v (show a+1 ≤ b by omega)
    change (siteRun D pad v (a+1)).val ≤ (siteRun D pad v b).val at hm
    rw [ha] at hp
    rw [hb] at hm
    omega
  rcases lt_trichotomy i k with h|h|h
  · exact (no_later i k h hi hk).elim
  · exact h
  · exact (no_later k i h hk hi).elim

def liveStart (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (P : Measure (Path N Z)) (T : Measure (ℕ → Ξ)) (n : ℕ) (s : Site N) : Measure Z :=
  ((P.prod T).restrict (liveArrival D pad n s)).map (fun v => v.1 s)

omit [MeasurableSpace A] in
theorem liveStart_le_gridMarginal (D : State N Z × Ξ → Draw J A)
    (pad : Draw J A) (P : Measure (Path N Z)) (T : Measure (ℕ → Ξ))
    [IsProbabilityMeasure T] (n : ℕ) (s : Site N) :
    liveStart D pad P T n s ≤ P.map (fun p => p s) := by
  have hm : Measurable (fun v : Sample N Z Ξ => v.1 s) :=
    (measurable_pi_apply s).comp measurable_fst
  calc
    _ ≤ (P.prod T).map (fun v : Sample N Z Ξ => v.1 s) :=
      Measure.map_mono (Measure.restrict_le_self) hm
    _ = _ := by
      change (P.prod T).map ((fun p : Path N Z => p s) ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply s) measurable_fst,
        (show (P.prod T).map Prod.fst = P from Measure.fst_prod)]

theorem liveStart_apply_exactLaw (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (P : Measure (Path N Z)) [IsProbabilityMeasure P]
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T]
    (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (K : Site N × Site N → Kernel Z Z) [∀ b, IsMarkovKernel (K b)]
    (S : Kernel (State N Z) (Level J)) (R : Kernel (State N Z × Level J) A)
    [IsMarkovKernel S] [IsMarkovKernel R]
    (hD : Measurable D) (hT : FreshCuts T τ) (hK : DeterministicMarkov P K)
    (hdiag : ∀ s, K (s,s) = Kernel.id)
    (hrow : ∀ x : State N Z, x.1.val < N → τ.map (fun w => D (x,w)) = (S ⊗ₖ R) x)
    (n : ℕ) (s : Site N) {B : Set Z} (hB : MeasurableSet B) :
    liveStart D pad P T n s B =
      exactLaw S R pad (pairRows K) (initialMarginal P) n (visitEvent n s B) := by
  let F : Sample N Z Ξ → Z := fun v => v.1 s
  have hm : Measurable F := (measurable_pi_apply s).comp measurable_fst
  rw [← recorded_law_eq_exactLaw D pad hD P T τ hT K hK hdiag S R hrow n,
    Measure.map_apply (measurable_recorded D pad hD n) (measurableSet_visitEvent n s B hB)]
  change ((P.prod T).restrict (liveArrival D pad n s)).map F B = _
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hB.preimage hm)]
  congr 1
  ext v
  change F v ∈ B ∧ v ∈ liveArrival D pad n s ↔ recorded D pad v n ∈ visitEvent n s B
  constructor
  · rintro ⟨hz, i, hi, hs, ha⟩
    refine Set.mem_iUnion.2 ⟨⟨i,hi⟩,?_⟩
    change (stateAt i (frestrictLe₂ (Nat.le_of_lt hi) (recorded D pad v n))).1 = s ∧
      s.val < N ∧ (stateAt i (frestrictLe₂ (Nat.le_of_lt hi) (recorded D pad v n))).2 ∈ B
    rw [recorded_restrict, stateAt_recorded]
    exact ⟨hs,ha,by simpa [F,current,readState,hs] using hz⟩
  · intro hv
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hv
    change (stateAt i (frestrictLe₂ (Nat.le_of_lt i.isLt) (recorded D pad v n))).1 = s ∧
      s.val < N ∧ (stateAt i (frestrictLe₂ (Nat.le_of_lt i.isLt) (recorded D pad v n))).2 ∈ B at hi
    rw [recorded_restrict, stateAt_recorded] at hi
    have he : siteRun D pad v i = s := hi.1
    exact ⟨by simpa [F,current,readState,he] using hi.2.2,⟨i.val,i.isLt,he,hi.2.1⟩⟩

def selectedStart (P : Measure Z) (S : Kernel (State N Z) (Level J))
    (s : Site N) (j : Level J) : Measure Z :=
  P.withDensity (fun z => S (s,z) {j})

theorem selectedStart_le (P : Measure Z) (S : Kernel (State N Z) (Level J))
    [IsMarkovKernel S] (s : Site N) (j : Level J) :
    selectedStart P S s j ≤ P := by
  unfold selectedStart
  calc
    _ ≤ P.withDensity 1 := withDensity_mono (ae_of_all _ fun z => by
      have h := measure_mono (subset_univ ({j} : Set (Level J))) (μ := S (s,z))
      simpa using h)
    _ = P := withDensity_one

/-- Propensity thinning is exactly restricting the joint selector law
to the selected level and projecting to the start state. -/
theorem selectedStart_eq_restrict_selector (P : Measure Z) [SFinite P]
    (S : Kernel (State N Z) (Level J)) [IsMarkovKernel S] (s : Site N) (j : Level J) :
    selectedStart P S s j =
      ((P ⊗ₘ S.comap (fun z => (s,z)) measurable_prodMk_left).restrict
        (Prod.snd ⁻¹' {j})).map Prod.fst := by
  apply Measure.ext
  intro B hB
  have he : (Prod.fst ⁻¹' B : Set (Z × Level J)) ∩ (Prod.snd ⁻¹' {j}) =
      B ×ˢ {j} := rfl
  rw [selectedStart, withDensity_apply _ hB, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (hB.preimage measurable_fst), he,
    Measure.compProd_apply_prod hB (MeasurableSet.singleton j)]
  rfl

theorem selectedStart_prod_map_fst (P : Measure Z) (S : Kernel (State N Z) (Level J))
    (s : Site N) (j : Level J) (σ : Measure V) [IsProbabilityMeasure σ] :
    ((selectedStart P S s j).prod σ).map Prod.fst = selectedStart P S s j :=
  Measure.fst_prod

open SqrtDiffusion.Diffusion in
omit [MeasurableSpace A] in
theorem analyticPanel_selectedStart_le_channel {ι : Type u} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (D : State N (EuclideanSpace ℝ ι) × Ξ → Draw J A) (pad : Draw J A)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T]
    (S : Kernel (State N (EuclideanSpace ℝ ι)) (Level J)) [IsMarkovKernel S]
    (n : ℕ) (s : Site N) (j : Level J) (σ : Measure V) [IsProbabilityMeasure σ] :
    ((selectedStart (liveStart D pad (analyticPanelGridLaw prior hC hm heta hab N) T n s)
        S s j).prod σ).map Prod.fst ≤ Channel.outputLaw prior (uniformClock a b s) := by
  rw [selectedStart_prod_map_fst]
  exact (selectedStart_le _ S s j).trans
    ((liveStart_le_gridMarginal D pad _ T n s).trans
      (le_of_eq (analyticPanelGrid_marginal prior hC hm heta hab hN s)))

end SqrtDiffusion.NovemberGridPadding.SinglePath
