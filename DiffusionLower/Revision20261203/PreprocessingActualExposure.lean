import DiffusionLower.Revision20261203.PreprocessingExposure
import DiffusionLower.Model.Measurability

/-! An actual offline adaptive execution exposes at most its query
count plus the number of training observations. Replacement of all other
private books preserves the observed data, all active answers and the
entire saved state. This supplies the operational hypotheses of the
unexposed-product lemma for the two labeled families. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I X Ω D Q R O : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace D]
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]
  {N : ℕ}

def selectedTrainingLabels (j : Fin N → I) : Finset I :=
  Finset.univ.image j

omit [Fintype I] in
theorem selectedTrainingLabels_card (j : Fin N → I) : (selectedTrainingLabels j).card ≤ N := by
  unfold selectedTrainingLabels
  exact Finset.card_image_le.trans_eq (by simp)

def exposedThroughOffline (A : Algorithm (D × Ω) Q R O) (j : Fin N → I)
    (seed : Ω) (D0 : D) (f : Q → R) (pick : Q → Option I) : Finset I := by
  classical
  exact if A.Halts f (D0,seed) then
    selectedTrainingLabels j ∪ Finset.univ.filter (fun k =>
      ∃ i, A.Active f (D0,seed) i ∧ pick (A.nthQuery f (D0,seed) i)=some k)
  else Finset.univ

theorem exposedThroughOffline_charged (A : Algorithm (D × Ω) Q R O) (j : Fin N → I)
    (seed : Ω) (D0 : D) (f : Q → R) (pick : Q → Option I) :
    ((exposedThroughOffline A j seed D0 f pick).card:ℝ≥0∞) ≤ (N:ℝ≥0∞)+A.queryCount f (D0,seed) := by
  classical
  by_cases h : A.Halts f (D0,seed)
  · let k := A.haltTime f (D0,seed)
    let J := Finset.univ.filter (fun u : I =>
      ∃ i, A.Active f (D0,seed) i ∧ pick (A.nthQuery f (D0,seed) i)=some u)
    let T := (Finset.range k).image (fun i => pick (A.nthQuery f (D0,seed) i))
    have hJ : J.image some ⊆ T := by
      rintro u hu
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨i,hia,hir⟩ := (Finset.mem_filter.1 hl).2
      exact Finset.mem_image.2 ⟨i,Finset.mem_range.2 ((A.active_iff_lt_haltTime h i).1 hia),hir⟩
    have hk : J.card ≤ k := by
      rw [← Finset.card_image_of_injective J (Option.some_injective I)]
      exact (Finset.card_le_card hJ).trans (Finset.card_image_le.trans_eq (Finset.card_range k))
    rw [exposedThroughOffline,ite_eq_left h,A.queryCount_eq_haltTime h]
    have H : (selectedTrainingLabels j ∪ J).card ≤ N+k :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (selectedTrainingLabels_card j) hk)
    exact_mod_cast H
  · rw [A.queryCount_eq_top_of_not_halts h,add_top]
    exact le_top

omit [MeasurableSpace X] in
theorem exposedThroughOffline_replacement
    (A : Algorithm (D × Ω) Q R O) (j : Fin N → I) (seed : Ω)
    (data : (I → X) → D) (oracle : (I → X) → Q → R) (pick : Q → Option I)
    (hData : ∀ x y, (∀ i, y (j i)=x (j i)) → data y=data x)
    (hReply : ∀ x y q, (∀ k, pick q=some k → y k=x k) → oracle y q=oracle x q)
    {x y : I → X}
    (hKeep : ∀ k ∈ exposedThroughOffline A j seed (data x) (oracle x) pick, y k=x k) :
    data y=data x ∧
      exposedThroughOffline A j seed (data y) (oracle y) pick =
      exposedThroughOffline A j seed (data x) (oracle x) pick ∧
      A.result (oracle y) (data y,seed)=A.result (oracle x) (data x,seed) := by
  classical
  let t := (data x,seed)
  by_cases h : A.Halts (oracle x) t
  · have hd : data y = data x := hData x y (fun i => hKeep (j i) (by
      unfold exposedThroughOffline
      rw [ite_eq_left h]
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩)))
    have hagree (i : ℕ) (hi : A.Active (oracle x) t i) :
        oracle x (A.nthQuery (oracle x) t i)=oracle y (A.nthQuery (oracle x) t i) := by
      symm
      apply hReply
      intro k hk
      apply hKeep
      rw [exposedThroughOffline,ite_eq_left h]
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,i,hi,hk⟩)
    obtain ⟨hy,hTime,hOut⟩ := A.result_congr h hagree
    refine ⟨hd,?_,?_⟩
    · rw [hd,exposedThroughOffline,exposedThroughOffline,ite_eq_left hy,ite_eq_left h]
      congr 1
      apply Finset.filter_congr
      intro l hl
      constructor
      · rintro ⟨i,hi,hq⟩
        have hi' := ((A.active_iff_lt_haltTime hy i).1 hi).trans_le hTime.le
        have hAct := (A.active_iff_lt_haltTime h i).2 hi'
        have hTr := A.transcript_congr t
          (fun k hk => hagree k ((A.active_iff_lt_haltTime h k).2 hk)) i hi'.le
        exact ⟨i,hAct,by unfold Algorithm.nthQuery at *; rwa [hTr]⟩
      · rintro ⟨i,hi,hq⟩
        have hi' := ((A.active_iff_lt_haltTime h i).1 hi).trans_le hTime.ge
        have hAct := (A.active_iff_lt_haltTime hy i).2 hi'
        have hTr := A.transcript_congr t
          (fun k hk => hagree k ((A.active_iff_lt_haltTime h k).2 hk)) i
          ((A.active_iff_lt_haltTime h i).1 hi).le
        exact ⟨i,hAct,by unfold Algorithm.nthQuery at *; rwa [← hTr]⟩
    · rw [hd]
      exact hOut
  · have e : y=x := funext (fun k => hKeep k (by
      rw [exposedThroughOffline,ite_eq_right h]; exact Finset.mem_univ k))
    subst y
    exact ⟨rfl,rfl,rfl⟩

theorem exposedThroughOffline_measurableCells
    (A : Algorithm (D × Ω) Q R O) (j : Fin N → I) (seed : Ω)
    (data : (I → X) → D) (oracle : (I → X) → Q → R) (pick : Q → Option I)
    (hd : Measurable data) (hO : Measurable (fun p : (I → X) × Q => oracle p.1 p.2))
    (hPick : ∀ l, MeasurableSet {q | pick q=some l}) (J : Finset I) :
    MeasurableSet {x | exposedThroughOffline A j seed (data x) (oracle x) pick=J} := by
  classical
  let e := fun x : I → X => (x,(data x,seed))
  have hSeed : Measurable e := measurable_id.prodMk (hd.prodMk measurable_const)
  let H := {x : I → X | A.Halts (oracle x) (data x,seed)}
  have hH : MeasurableSet H := (A.measurableSet_halts hO).preimage hSeed
  let used := fun l : I => {x : I → X | ∃ i, A.Active (oracle x) (data x,seed) i ∧
    pick (A.nthQuery (oracle x) (data x,seed) i)=some l}
  have hUsed (l : I) : MeasurableSet (used l) := by
    have he : used l = ⋃ i : ℕ, {x : I → X | A.Active (oracle x) (data x,seed) i} ∩
        (fun x => A.nthQuery (oracle x) (data x,seed) i) ⁻¹' {q | pick q=some l} := by
      ext x
      simp [used]
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    have ha : MeasurableSet {x | A.Active (oracle x) (data x,seed) i} :=
      (A.measurableSet_active hO i).preimage hSeed
    have hq : Measurable (fun x : I → X => A.nthQuery (oracle x) (data x,seed) i) :=
      (A.measurable_nthQuery hO i).comp hSeed
    exact ha.inter ((hPick l).preimage hq)
  let g := fun l : I => {x : I → X | l ∈ exposedThroughOffline A j seed (data x) (oracle x) pick}
  have hg (l : I) : MeasurableSet (g l) := by
    by_cases hl : l∈selectedTrainingLabels j
    · have he : g l=univ := by
        ext x
        by_cases h : A.Halts (oracle x) (data x,seed) <;> simp [g,exposedThroughOffline,h,hl]
      rw [he]
      exact MeasurableSet.univ
    · have he : g l=(H ∩ used l) ∪ Hᶜ := by
        ext x
        by_cases h : A.Halts (oracle x) (data x,seed) <;> simp [g,exposedThroughOffline,h,hl,H,used]
      rw [he]
      exact (hH.inter (hUsed l)).union hH.compl
  have he : {x | exposedThroughOffline A j seed (data x) (oracle x) pick=J} =
      ⋂ l : I, if l∈J then g l else (g l)ᶜ := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h l
      by_cases hl : l∈J <;> simp [g,h,hl]
    · intro h
      ext l
      specialize h l
      by_cases hl : l∈J <;> simp_all [g]
  rw [he]
  exact MeasurableSet.iInter (fun l => by split_ifs; exacts [hg l,(hg l).compl])

/-- Actual labeled data and offline score replies fit the exact
replenishment theorem, conditional on a fixed data-generation and
preprocessing seed. The law preserves all observed data and saved output. -/
theorem actualOffline_unexposed_replenishment
    (A : Algorithm (D × Ω) Q R O) (j : Fin N → I) (seed : Ω)
    (data : (I → X) → D) (oracle : (I → X) → Q → R) (pick : Q → Option I)
    (hd : Measurable data) (hO : Measurable (fun p : (I → X) × Q => oracle p.1 p.2))
    (hPick : ∀ l, MeasurableSet {q | pick q=some l})
    (hData : ∀ x y, (∀ i, y (j i)=x (j i)) → data y=data x)
    (hReply : ∀ x y q, (∀ k, pick q=some k → y k=x k) → oracle y q=oracle x q)
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)] :
    let exposed := fun x => exposedThroughOffline A j seed (data x) (oracle x) pick
    let save := fun x => (data x,A.result (oracle x) (data x,seed))
    ((Measure.pi ν).prod (Measure.pi ν)).map (fun z => (save z.1,z.1)) =
      ((Measure.pi ν).prod (Measure.pi ν)).map
        (fun z => (save z.1,keepExposed (exposed z.1) z.1 z.2)) := by
  intro exposed save
  have hSave : Measurable save := hd.prodMk ((A.measurable_result hO).comp
    (measurable_id.prodMk (hd.prodMk measurable_const)))
  refine saved_state_replenishment ν exposed
    (exposedThroughOffline_measurableCells A j seed data oracle pick hd hO hPick)
    ?_ save hSave ?_
  · intro x y h
    exact (exposedThroughOffline_replacement A j seed data oracle pick hData hReply h).2.1
  · intro x y h
    obtain ⟨h1,_,h3⟩ := exposedThroughOffline_replacement A j seed data oracle pick hData hReply h
    exact Prod.ext h1 h3

end
end DiffusionLower.Revision20261203
