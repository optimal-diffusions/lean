import Mathlib.MeasureTheory.Constructions.Pi

/-! Resampling the unexposed coordinates after an adaptive exposure.
This is an exact product-measure statement and does not require a regular
conditional distribution of the saved transcript. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

/-- Keep the exposed entries and take the rest from an independent copy. -/
def keepExposed (J : Finset I) (x y : I → X) (i : I) : X := if i ∈ J then x i else y i

def swapUnexposed (J : Finset I) (z : (I → X) × (I → X)) : (I → X) × (I → X) :=
  (keepExposed J z.1 z.2,keepExposed J z.2 z.1)

theorem swapUnexposed_measurePreserving (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (J : Finset I) :
    MeasurePreserving (swapUnexposed (X:=X) J) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow X X I
  let z := fun i : I => if i ∈ J then id else (Prod.swap : X × X → X × X)
  have hz (i : I) : MeasurePreserving (z i) ((ν i).prod (ν i)) ((ν i).prod (ν i)) := by
    by_cases hi : i ∈ J
    · simpa only [z,hi,ite_true] using MeasurePreserving.id ((ν i).prod (ν i))
    · simpa only [z,hi,ite_false] using
        (show MeasurePreserving (Prod.swap : X × X → X × X) ((ν i).prod (ν i)) ((ν i).prod (ν i)) from
          ⟨measurable_swap,Measure.prod_swap⟩)
  have he := measurePreserving_arrowProdEquivProdArrow X X I ν ν
  have hPi := measurePreserving_pi (fun i => (ν i).prod (ν i)) (fun i => (ν i).prod (ν i)) hz
  have h := he.comp (hPi.comp (MeasurePreserving.symm e he))
  convert h using 1
  funext a
  ext i
  · change (if i ∈ J then a.1 i else a.2 i) = (z i (a.1 i,a.2 i)).1
    by_cases hi : i ∈ J <;> simp [z,hi]
  · change (if i ∈ J then a.2 i else a.1 i) = (z i (a.1 i,a.2 i)).2
    by_cases hi : i ∈ J <;> simp [z,hi]

/-- The exposure set itself can depend on every previous answer. The sole
constraint is operational: any replacement preserving its observed entries
leaves the exposure set unchanged. -/
theorem adaptive_unexposed_swap_preserves_product (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (exposed : (I → X) → Finset I)
    (hMeas : ∀ J, MeasurableSet {x | exposed x = J})
    (hStable : ∀ x y : I → X, (∀ i ∈ exposed x, y i = x i) → exposed y = exposed x) :
    MeasurePreserving (fun z => swapUnexposed (exposed z.1) z)
      ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) := by
  let μ := (Measure.pi ν).prod (Measure.pi ν)
  let E : Finset I → Set ((I → X) × (I → X)) := fun J => {z | exposed z.1 = J}
  let F : ((I → X) × (I → X)) → ((I → X) × (I → X)) :=
    fun z => swapUnexposed (exposed z.1) z
  have hE (J : Finset I) : MeasurableSet (E J) := (hMeas J).preimage measurable_fst
  have hFixed (J : Finset I) := swapUnexposed_measurePreserving ν J
  have hOwn (J : Finset I) (z : (I → X) × (I → X)) (hz : z ∈ E J) :
      swapUnexposed J z ∈ E J := by
    change exposed z.1 = J at hz
    change exposed (keepExposed J z.1 z.2) = J
    apply (hStable z.1 _ ?_).trans hz
    intro i hi
    simp [keepExposed,hz ▸ hi]
  have hInv (J : Finset I) (z : (I → X) × (I → X)) :
      swapUnexposed J (swapUnexposed J z)=z := by
    ext i <;> by_cases hi : i ∈ J <;> simp [swapUnexposed,keepExposed,hi]
  have hEquiv (J : Finset I) (z : (I → X) × (I → X)) : swapUnexposed J z ∈ E J ↔ z ∈ E J := by
    refine ⟨?_,hOwn J z⟩
    intro h
    simpa only [hInv] using hOwn J (swapUnexposed J z) h
  have hPre (s : Set ((I → X) × (I → X))) : F ⁻¹' s =
      ⋃ J : Finset I, swapUnexposed J ⁻¹' (s ∩ E J) := by
    ext z
    constructor
    · intro hz
      apply mem_iUnion.2
      exact ⟨exposed z.1,hz,hOwn _ z rfl⟩
    · intro hz
      obtain ⟨J,hJ,hz⟩ := mem_iUnion.1 hz
      have hn : exposed z.1 = J := (hEquiv J z).1 hz
      change swapUnexposed (exposed z.1) z ∈ s
      rw [hn]
      exact hJ
  have hF : Measurable F := by
    intro s hs
    rw [hPre]
    exact MeasurableSet.iUnion fun J => (hs.inter (hE J)).preimage (hFixed J).measurable
  refine ⟨hF,?_⟩
  ext s hs
  rw [Measure.map_apply hF hs,hPre]
  change μ (⋃ J : Finset I, swapUnexposed J ⁻¹' (s ∩ E J)) = μ s
  have hDisj : Pairwise (fun J K : Finset I =>
      Disjoint (swapUnexposed J ⁻¹' (s ∩ E J)) (swapUnexposed K ⁻¹' (s ∩ E K))) := by
    intro J K hJK
    refine Set.disjoint_left.2 (fun z hzJ hzK => hJK ?_)
    exact ((hEquiv J z).1 hzJ.2).symm.trans ((hEquiv K z).1 hzK.2)
  rw [measure_iUnion hDisj (fun J => (hs.inter (hE J)).preimage (hFixed J).measurable)]
  have hPull (J : Finset I) : μ (swapUnexposed J ⁻¹' (s ∩ E J)) = μ (s ∩ E J) := by
    rw [← Measure.map_apply (hFixed J).measurable (hs.inter (hE J)),(hFixed J).map_eq]
  simp_rw [hPull]
  have hDisj' : Pairwise (fun J K : Finset I => Disjoint (s ∩ E J) (s ∩ E K)) := by
    intro J K hJK
    exact Set.disjoint_left.2 (fun z hzJ hzK => hJK (hzJ.2.symm.trans hzK.2))
  rw [← measure_iUnion hDisj' (fun J => hs.inter (hE J))]
  congr 1
  ext z
  simp only [mem_iUnion,mem_inter_iff]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨exposed z.1,h,rfl⟩⟩

/-- The complete saved state and the actual post-exposure hidden book have
the same joint law as that state and an independently replenished book.
The exposed entries are unchanged in the latter book. -/
theorem saved_state_replenishment {S : Type*} [MeasurableSpace S]
    (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (exposed : (I → X) → Finset I) (hMeas : ∀ J, MeasurableSet {x | exposed x=J})
    (hStable : ∀ x y : I → X, (∀ i ∈ exposed x, y i=x i) → exposed y=exposed x)
    (save : (I → X) → S) (hSave : Measurable save)
    (hState : ∀ x y : I → X, (∀ i ∈ exposed x, y i=x i) → save y=save x) :
    ((Measure.pi ν).prod (Measure.pi ν)).map (fun z => (save z.1,z.1)) =
      ((Measure.pi ν).prod (Measure.pi ν)).map
        (fun z => (save z.1,keepExposed (exposed z.1) z.1 z.2)) := by
  have hPres := adaptive_unexposed_swap_preserves_product ν exposed hMeas hStable
  let μ := (Measure.pi ν).prod (Measure.pi ν)
  let e := fun z : (I → X) × (I → X) => swapUnexposed (exposed z.1) z
  let f := fun z : (I → X) × (I → X) => (save z.1,z.1)
  have hf : Measurable f := (hSave.comp measurable_fst).prodMk measurable_fst
  have hId : f ∘ e = (fun z : (I → X) × (I → X) =>
      (save z.1,keepExposed (exposed z.1) z.1 z.2)) := by
    funext z
    have hKeep : ∀ i ∈ exposed z.1, keepExposed (exposed z.1) z.1 z.2 i=z.1 i :=
      fun i hi => ite_eq_left hi
    exact Prod.ext (hState _ _ hKeep) rfl
  calc
    _ = (μ.map e).map f := by rw [hPres.map_eq]
    _ = _ := by rw [Measure.map_map hf hPres.measurable,hId]

end
end DiffusionLower.Revision20261203
