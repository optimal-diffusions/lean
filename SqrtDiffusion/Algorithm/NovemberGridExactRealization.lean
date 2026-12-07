import SqrtDiffusion.Algorithm.NovemberGridFreshTape
import SqrtDiffusion.Algorithm.NovemberGridSelectedEndpoint

/-! Identify the finite kernel-chain history with the actual readout of one
exact path and a fresh independent selector/predictor tape. The only
stochastic inputs are deterministic-time Markov kernels and the one-round
seed program law. -/

open MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A Ξ : Type u} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

/-- Diagonal versions are selectable without changing any live row. -/
def identityDiagonal (K : Site N × Site N → Kernel Z Z)
    (a : Site N × Site N) : Kernel Z Z :=
  if a.1 = a.2 then Kernel.id else K a

instance (K : Site N × Site N → Kernel Z Z) [∀ b, IsMarkovKernel (K b)]
    (a : Site N × Site N) : IsMarkovKernel (identityDiagonal K a) := by
  unfold identityDiagonal
  split_ifs <;> infer_instance

@[simp] theorem identityDiagonal_self (K : Site N × Site N → Kernel Z Z) (s : Site N) :
    identityDiagonal K (s,s) = Kernel.id := by simp [identityDiagonal]

theorem deterministicMarkov_identityDiagonal (P : Measure (Path N Z))
    (K : Site N × Site N → Kernel Z Z) (hK : DeterministicMarkov P K) :
    DeterministicMarkov P (identityDiagonal K) := by
  intro a b hab F hF
  by_cases h : a = b
  · subst b
    simp only [identityDiagonal_self, Kernel.id_apply]
    apply lintegral_congr
    intro x
    exact (lintegral_dirac' (x a) (hF.comp (measurable_const.prodMk measurable_id))).symm
  · simpa [identityDiagonal, h] using hK a b hab F hF

def pairRows (K : Site N × Site N → Kernel Z Z) (a : Addr N J) : Kernel Z Z :=
  K (a.1,nextSite a.1 a.2)

instance (K : Site N × Site N → Kernel Z Z) [∀ b, IsMarkovKernel (K b)] (a : Addr N J) :
    IsMarkovKernel (pairRows K a) := by unfold pairRows; infer_instance

def tagSelected (i : ℕ) (q : Observed N J Z A i × Z) : Observed N J Z A i × State N Z :=
  (q.1,((endpointInput i q.1).1.2,q.2))

theorem measurable_tagSelected (i : ℕ) :
    Measurable (tagSelected (N := N) (J := J) (Z := Z) (A := A) i) :=
  measurable_fst.prodMk
    ((measurable_snd.comp (measurable_fst.comp ((measurable_endpointInput i).comp
      measurable_fst))).prodMk measurable_snd)

theorem taggedSelected_row (K : Site N × Site N → Kernel Z Z)
    [∀ b, IsMarkovKernel (K b)] (hdiag : ∀ s, K (s,s) = Kernel.id)
    (i : ℕ) (r : Observed N J Z A i) :
    (selectedEndpoint K i r).map (fun z => (tagSelected i (r,z)).2) =
      liftedCompletion (exactLookup (Ω := A) (pairRows K)) i r := by
  let p := liftedInput i r
  change (K (p.1.1,destination p) p.1.2).map (Prod.mk (destination p)) =
    paddedCompletion (exactLookup (Ω := A) (pairRows K)) p
  by_cases hp : p.1.1.val < N
  · rw [paddedCompletion_active _ _ hp, exactLookup_apply]
    rfl
  · have he : p.1.1.val = N := by have := p.1.1.isLt; omega
    have hd : destination p = p.1.1 := nextSite_terminal _ _ he
    rw [paddedCompletion_inactive _ _ hp, hd, hdiag, Kernel.id_apply,
      Measure.map_dirac' measurable_prodMk_left]

private theorem compProd_map_tag {H W V : Type*} [MeasurableSpace H] [MeasurableSpace W]
    [MeasurableSpace V] (P : Measure H) [SFinite P]
    (E : Kernel H W) (C : Kernel H V) [IsMarkovKernel E] [IsMarkovKernel C]
    (tag : H × W → H × V) (ht : Measurable tag)
    (hfst : ∀ p, (tag p).1 = p.1)
    (hrow : ∀ x, (E x).map (fun w => (tag (x,w)).2) = C x) :
    (P ⊗ₘ E).map tag = P ⊗ₘ C := by
  apply Measure.ext_of_lintegral
  intro U hU
  have hUt : Measurable (fun p : H × W => U (tag p)) := hU.comp ht
  rw [lintegral_map hU ht, Measure.lintegral_compProd hUt, Measure.lintegral_compProd hU]
  apply lintegral_congr
  intro x
  have htu : Measurable (fun w => (tag (x,w)).2) :=
    measurable_snd.comp (ht.comp measurable_prodMk_left)
  have hUv : Measurable (fun v : V => U (x,v)) := hU.comp measurable_prodMk_left
  rw [← hrow x, lintegral_map hUv htu]
  exact lintegral_congr fun w => by
    have he := hfst (x,w)
    exact congrArg U (Prod.ext he rfl)

variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
variable (P : Measure (Path N Z)) [IsProbabilityMeasure P]
  (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T]
  (τ : Measure Ξ) [IsProbabilityMeasure τ] (hT : FreshCuts T τ)
  (K : Site N × Site N → Kernel Z Z) [∀ b, IsMarkovKernel (K b)]
  (hK : DeterministicMarkov P K) (hdiag : ∀ s, K (s,s) = Kernel.id)
  (selector : Kernel (State N Z) (Level J)) (predictor : Kernel (State N Z × Level J) A)
  [IsMarkovKernel selector] [IsMarkovKernel predictor]
  (hrow : ∀ x : State N Z, x.1.val < N →
      τ.map (fun w => D (x,w)) = (selector ⊗ₖ predictor) x)

include hD hT hK hdiag hrow in
private theorem recorded_successor_law (i : ℕ) :
    (P.prod T).map (fun v => recorded D pad v (i+1)) =
      ((((P.prod T).map (fun v => recorded D pad v i)) ⊗ₘ
        (liftedRecording selector predictor pad i ⊗ₖ
         liftedCompletion (exactLookup (Ω := A) (pairRows K)) i))).map (recordedAppend i) := by
  let R := (P.prod T).map (fun v => observed D pad v i)
  let append := (recordedAppend (H := State N Z) (E := Draw J A × State N Z) i)
  let assoc := (MeasurableEquiv.prodAssoc :
    (History N J Z A i × Draw J A) × State N Z ≃ᵐ
      History N J Z A i × (Draw J A × State N Z))
  have hApp (v : Sample N Z Ξ) :
      append (assoc (tagSelected i (observedAndEndpoint D pad v i))) =
        recorded D pad v (i+1) := by
    change append (recorded D pad v i,
      (drawAt D pad v i (siteRun D pad v i),
        ((endpointInput i (observed D pad v i)).1.2,v.1 (siteRun D pad v (i+1))))) = _
    unfold endpointInput observed
    rw [stateAt_recorded]
    rfl
  calc
    _ = (((P.prod T).map (fun v => observedAndEndpoint D pad v i)).map
        (tagSelected i)).map (append ∘ assoc) := by
      rw [Measure.map_map (append.measurable.comp assoc.measurable) (measurable_tagSelected i),
        Measure.map_map ((append.measurable.comp assoc.measurable).comp (measurable_tagSelected i))
          (measurable_observedAndEndpoint D pad hD i)]
      congr 1
      exact funext fun v => (hApp v).symm
    _ = (R ⊗ₘ liftedCompletion (exactLookup (Ω := A) (pairRows K)) i).map (append ∘ assoc) := by
      rw [observed_endpoint_joint_law D pad hD P T K hK i]
      exact congrArg (fun ν => ν.map (append ∘ assoc))
        (compProd_map_tag R (selectedEndpoint K i)
          (liftedCompletion (exactLookup (Ω := A) (pairRows K)) i) (tagSelected i)
          (measurable_tagSelected i) (fun _ => rfl) (taggedSelected_row K hdiag i))
    _ = _ := by
      unfold R
      rw [observed_joint_law D pad hD P T τ hT selector predictor hrow i,
        ← Measure.map_map append.measurable assoc.measurable, Measure.compProd_assoc']

def initialMarginal (P : Measure (Path N Z)) : Measure Z := P.map (fun x => x 0)

instance (P : Measure (Path N Z)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (initialMarginal P) := by unfold initialMarginal; infer_instance

omit [IsProbabilityMeasure P] in
private theorem recorded_initial_law :
    (P.prod T).map (fun v => recorded D pad v 0) =
      ((initialMarginal P).map (startTag (N := N))).map
        (initialRecorded (H := State N Z) (E := Draw J A × State N Z)) := by
  have hstart : Measurable (startTag (N := N) (Z := Z)) := measurable_prodMk_left
  let eval : Path N Z → Z := fun p => p 0
  have heval : Measurable eval := measurable_pi_apply _
  let tag : Z → History N J Z A 0 := fun z => initialRecorded (startTag z)
  have htag : Measurable tag := initialRecorded.measurable.comp hstart
  change (P.prod T).map ((tag ∘ eval) ∘ Prod.fst) = _
  rw [← Measure.map_map (htag.comp heval) measurable_fst,
    (show (P.prod T).map Prod.fst = P from Measure.fst_prod),
    ← Measure.map_map htag heval]
  exact (Measure.map_map initialRecorded.measurable hstart).symm

include hD hT hK hdiag hrow in
/-- Whole finite history law, not just a marginal. Both live choices and
the exact endpoint are formed from the one global path/tape sample. -/
theorem recorded_law_eq_exactLaw (i : ℕ) :
    (P.prod T).map (fun v => recorded D pad v i) =
      exactLaw selector predictor pad (pairRows K) (initialMarginal P) i := by
  induction i with
  | zero =>
    unfold exactLaw sharedRecordingLaw
    rw [finiteHistoryLaw_zero]
    exact recorded_initial_law D pad P T
  | succ i ih =>
    rw [recorded_successor_law D pad hD P T τ hT K hK hdiag selector predictor hrow i, ih]
    unfold exactLaw sharedRecordingLaw
    rw [← finiteHistoryLaw_recorded_next, Measure.map_map
      (recordedAppend i).measurable (recordedAppend i).symm.measurable]
    simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]

include hD hT hK hdiag hrow in
/-- The exact-history returned law, after the supplied terminal scaling
map, is the deterministic terminal marginal of the same global path. -/
theorem exactLaw_terminal_output {Y : Type*} [MeasurableSpace Y] {i : ℕ} (hi : N ≤ i)
    (scale : Z → Y) (hscale : Measurable scale) :
    (exactLaw selector predictor pad (pairRows K) (initialMarginal P) i).map
        (fun h => scale (stateAt i h).2) =
      (P.map (fun x => x (terminal N))).map scale := by
  have hm : Measurable (fun h : History N J Z A i => scale (stateAt i h).2) :=
    hscale.comp (measurable_snd.comp (measurable_stateAt i))
  rw [← recorded_law_eq_exactLaw D pad hD P T τ hT K hK hdiag selector predictor hrow i,
    Measure.map_map hm (measurable_recorded D pad hD i)]
  exact terminal_output_law D pad P T hi scale hscale

omit [MeasurableSpace Ξ] in
theorem recorded_restrict (v : Sample N Z Ξ) {i n : ℕ} (hin : i ≤ n) :
    frestrictLe₂ hin (recorded D pad v n) = recorded D pad v i := by
  induction n with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hin
    subst i
    rfl
  | succ n ih =>
    by_cases h : i ≤ n
    · calc
        _ = frestrictLe₂ h (frestrictLe₂ (Nat.le_succ n) (recorded D pad v (n+1))) := rfl
        _ = _ := by
          rw [recorded, recordedAppend_restrict]
          exact ih h
    · have he : i = n+1 := by omega
      subst i
      rfl

def visitEvent (n : ℕ) (s : Site N) (B : Set Z) : Set (History N J Z A n) :=
  ⋃ i : Fin n, {h | let x := stateAt i (frestrictLe₂ (Nat.le_of_lt i.isLt) h)
    x.1 = s ∧ s.val < N ∧ x.2 ∈ B}

theorem measurableSet_visitEvent (n : ℕ) (s : Site N) (B : Set Z) (hB : MeasurableSet B) :
    MeasurableSet (visitEvent (J := J) (A := A) n s B) := by
  apply MeasurableSet.iUnion
  intro i
  let f : History N J Z A n → State N Z := fun h =>
    stateAt i (frestrictLe₂ (Nat.le_of_lt i.isLt) h)
  have hm : Measurable f := (measurable_stateAt i).comp (measurable_frestrictLe₂ _)
  change MeasurableSet {h | (f h).1 = s ∧ s.val < N ∧ (f h).2 ∈ B}
  by_cases hs : s.val < N
  · have he : {h | (f h).1 = s ∧ s.val < N ∧ (f h).2 ∈ B} =
        ((Prod.fst ∘ f) ⁻¹' {s}) ∩ ((Prod.snd ∘ f) ⁻¹' B) := by
      ext h
      change ((f h).1 = s ∧ s.val < N ∧ (f h).2 ∈ B) ↔
        ((f h).1 = s ∧ (f h).2 ∈ B)
      simp only [hs, true_and]
    rw [he]
    exact ((MeasurableSet.singleton s).preimage (measurable_fst.comp hm)).inter
      (hB.preimage (measurable_snd.comp hm))
  · simp [hs]

include hD hT hK hdiag hrow in
/-- Unnormalized transfer for the actual exact adaptive history law. The
visit event is measurable in the final recorded history, which is itself
a pushforward of the single path/tape law. -/
theorem exactLaw_restricted_visits_le (n : ℕ) (s : Site N) (B : Set Z) (hB : MeasurableSet B) :
    exactLaw selector predictor pad (pairRows K) (initialMarginal P) n (visitEvent n s B) ≤
      P.map (fun x => x s) B := by
  rw [← recorded_law_eq_exactLaw D pad hD P T τ hT K hK hdiag selector predictor hrow n,
    Measure.map_apply (measurable_recorded D pad hD n) (measurableSet_visitEvent n s B hB)]
  have he : (fun v : Sample N Z Ξ => recorded D pad v n) ⁻¹' visitEvent n s B =
      {v | ∃ i < n, siteRun D pad v i = s ∧ s.val < N ∧
        (stateAt i (recorded D pad v i)).2 ∈ B} := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hv
      change (stateAt i (frestrictLe₂ (Nat.le_of_lt i.isLt) (recorded D pad v n))).1 = s ∧
        s.val < N ∧
        (stateAt i (frestrictLe₂ (Nat.le_of_lt i.isLt) (recorded D pad v n))).2 ∈ B at hi
      rw [recorded_restrict] at hi
      exact ⟨i,i.isLt,((congrArg Prod.fst (stateAt_recorded D pad v i)).symm.trans hi.1),hi.2⟩
    · rintro ⟨i,hi,hs,ha,hz⟩
      refine Set.mem_iUnion.2 ⟨⟨i,hi⟩,?_⟩
      change (stateAt i (frestrictLe₂ (Nat.le_of_lt hi) (recorded D pad v n))).1 = s ∧
        s.val < N ∧
        (stateAt i (frestrictLe₂ (Nat.le_of_lt hi) (recorded D pad v n))).2 ∈ B
      rw [recorded_restrict]
      exact ⟨(congrArg Prod.fst (stateAt_recorded D pad v i)).trans hs,ha,hz⟩
  rw [he]
  exact restricted_visits_le D pad P T n s B hB

end SqrtDiffusion.NovemberGridPadding.SinglePath
