import DiffusionLower.Revision20261203.PreprocessingJointExposure
import DiffusionLower.Revision20261203.PreprocessingExposureAveraging
import DiffusionLower.Revision20261203.PreprocessingFreshRecognition

/-! Adaptive visibility receiver for independent local bundles.
Each bundle may contain both the actual private book and arbitrary
prospective observations sampled from that book. These observations
need not admit a particular inverse-CDF realization. Only fresh
private books must be marginally independent across unexposed labels. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3800000
variable {I X D Q R Y Ω Ω' S : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace X] [MeasurableSpace D]
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace S]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableEq R]

theorem wrapped_fresh_recognition_after_adaptive_bundle_exposure
    {N : ℕ} (ν : I → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (A : Algorithm (D × Ω) Q R S) (F : Algorithm ((D × S) × Ω') Q R Y)
    (ω : Ω) (ω' : Ω') (j : Fin N → I) (data : (I → X) → D) (hD : Measurable data)
    (hData : ∀ x y : I → X, (∀ i, y (j i)=x (j i)) → data y=data x)
    (pick : Q → Option I) (hPick : ∀ i, MeasurableSet {q | pick q=some i})
    (oracle : (I → X) → Q → R)
    (hOracle : Measurable (fun p : (I → X) × Q => oracle p.1 p.2))
    (hReply : ∀ x y : I → X, ∀ q, (∀ i, pick q=some i → y i=x i) → oracle y q=oracle x q)
    (masked : Finset I → (I → X) → Q → R)
    (hMasked : ∀ J, Measurable (fun p : (I → X) × Q => masked J p.1 p.2))
    (test : Finset I → (I → X) → Y → Prop)
    (hTest : ∀ J, MeasurableSet {p : (I → X) × Y | test J p.1 p.2})
    (hTestStable : ∀ J (x y : I → X), (∀ i ∉ J, y i=x i) → ∀ o, test J x o ↔ test J y o)
    {ρ b : ℝ≥0∞}
    (hVis : ∀ J x q, Measure.pi ν {y | oracle (keepExposed J x y) q≠masked J x q}≤ρ)
    (hBlind : ∀ J o, Measure.pi ν {y | test J y o}≤b) :
    let P := Measure.pi ν
    let seen := fun x => exposedThroughOffline A j ω (data x) (oracle x) pick
    let seed := fun x => ((data x,A.result (oracle x) (data x,ω)),ω')
    P {x | test (seen x) x (F.result (oracle x) (seed x))} ≤
      6*ρ*(∫⁻ x, F.queryCount (oracle x) (seed x) ∂P)+b := by
  classical
  intro P seen seed
  let B := I → X
  have hSeen (J : Finset I) : MeasurableSet {x | seen x=J} :=
    exposedThroughOffline_measurableCells A j ω data oracle pick hD hOracle hPick J
  have hSt (x y : B) (h : ∀ i∈seen x, y i=x i) :
      seen y=seen x ∧ seed y=seed x := by
    obtain ⟨hd,he,hs⟩ := exposedThroughOffline_replacement A j ω data oracle pick hData hReply h
    exact ⟨he,Prod.ext (Prod.ext hd hs) rfl⟩
  let K := fun p : B × B => keepExposed (seen p.1) p.1 p.2
  have hK : Measurable K := measurable_keep_dynamic seen hSeen
  have hK' (p : B × B) : seen (K p)=seen p.1 ∧ seed (K p)=seed p.1 :=
    hSt _ _ (fun i hi => by simp [K,keepExposed,hi])
  have hK'' (p : B × B) (o : Y) : test (seen (K p)) (K p) o ↔ test (seen p.1) p.2 o := by
    rw [(hK' p).1]
    exact (hTestStable (seen p.1) p.2 (K p) (fun i hi => by simp [K,keepExposed,hi]) o).symm
  let p₀ := fun x : B => (x,(data x,ω))
  have hp₀ : Measurable p₀ := measurable_id.prodMk (hD.prodMk measurable_const)
  have hSeed : Measurable seed :=
    (hD.prodMk ((A.measurable_result hOracle).comp hp₀)).prodMk measurable_const
  let p₁ := fun x : B => (x,seed x)
  have hp₁ : Measurable p₁ := measurable_id.prodMk hSeed
  let N₁ := fun x : B => F.queryCount (oracle x) (seed x)
  let R₁ := fun x : B => F.result (oracle x) (seed x)
  have hN : Measurable N₁ := (measurable_family_query_count F oracle hOracle).comp hp₁
  have hR : Measurable R₁ := (F.measurable_result hOracle).comp hp₁
  let E := {x : B | test (seen x) x (R₁ x)}
  have hE : MeasurableSet E := by
    have hEq : E=⋃ J : Finset I, {x : B | seen x=J} ∩ (fun x : B => (x,R₁ x)) ⁻¹' {p | test J p.1 p.2} := by
      ext x
      simp only [E,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage]
      exact ⟨fun h => ⟨seen x,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [hEq]
    exact MeasurableSet.iUnion (fun J => (hSeen J).inter ((hTest J).preimage (measurable_id.prodMk hR)))
  let ref := fun x : B => masked (seen x) x
  let hid := fun x y : B => oracle (K (x,y))
  let W := fun x y : B => {q | hid x y q≠ref x q}
  have hRef : Measurable (fun p : B × Q => ref p.1 p.2) := by
    intro U hU
    have H : (fun p : B × Q => ref p.1 p.2) ⁻¹' U =
        ⋃ J : Finset I, {p : B × Q | seen p.1=J} ∩
          (fun p : B × Q => masked J p.1 p.2) ⁻¹' U := by
      ext p
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq,ref]
      exact ⟨fun h => ⟨seen p.1,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [H]
    exact MeasurableSet.iUnion (fun J => ((hSeen J).preimage measurable_fst).inter ((hMasked J) hU))
  have hHid : Measurable (fun p : (B × B) × Q => hid p.1.1 p.1.2 p.2) :=
    hOracle.comp ((hK.comp measurable_fst).prodMk measurable_snd)
  have hW : MeasurableSet {p : (B × B) × Q | p.2∈W p.1.1 p.1.2} := by
    have H : Measurable (fun p : (B × B) × Q => ref p.1.1 p.2) :=
      hRef.comp (by fun_prop : Measurable (fun p : (B × B) × Q => (p.1.1,p.2)))
    exact (measurableSet_eq_fun hHid H).compl
  have hSlice (x : B) (q : Q) : MeasurableSet {y | q∈W x y} :=
    hW.preimage (by fun_prop : Measurable (fun y : B => ((x,y),q)))
  have hSeedPair : Measurable (fun p : B × B => (p.1,seed p.1)) :=
    (measurable_id.prodMk hSeed).comp measurable_fst
  have hQm : Measurable (fun p : B × B => F.queryCount (hid p.1 p.2) (seed p.1)) :=
    (measurable_family_query_count F (fun p : B × B => hid p.1 p.2) hHid).comp
      (measurable_id.prodMk (hSeed.comp measurable_fst))
  have hHm : MeasurableSet {p : B × B | ∃ i, F.Active (ref p.1) (seed p.1) i ∧
      F.nthQuery (ref p.1) (seed p.1) i∈W p.1 p.2} := by
    have hEq : {p : B × B | ∃ i, F.Active (ref p.1) (seed p.1) i ∧
        F.nthQuery (ref p.1) (seed p.1) i∈W p.1 p.2} = ⋃ i : ℕ,
        {p : B × B | F.Active (ref p.1) (seed p.1) i} ∩
        {p : B × B | F.nthQuery (ref p.1) (seed p.1) i∈W p.1 p.2} := by
      ext p; simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    rw [hEq]
    apply MeasurableSet.iUnion
    intro i
    have H := (F.measurable_nthQuery hRef i).comp hSeedPair
    exact ((F.measurableSet_active hRef i).preimage hSeedPair).inter (hW.preimage (measurable_id.prodMk H))
  have hY : MeasurableSet {p : B × B | test (seen p.1) p.2 (F.result (ref p.1) (seed p.1))} := by
    let R₀ := fun p : B × B => F.result (ref p.1) (seed p.1)
    have hR₀ : Measurable R₀ := (F.measurable_result hRef).comp hSeedPair
    have H : {p : B × B | test (seen p.1) p.2 (R₀ p)}=⋃ J : Finset I,
        {p : B × B | seen p.1=J} ∩ (fun p : B × B => (p.2,R₀ p)) ⁻¹' {o | test J o.1 o.2} := by
      ext p
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage]
      exact ⟨fun h => ⟨seen p.1,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [H]
    exact MeasurableSet.iUnion (fun J => ((hSeen J).preimage measurable_fst).inter
      ((hTest J).preimage (measurable_snd.prodMk hR₀)))
  have hCost : (∫⁻ x, N₁ x ∂P)=∫⁻ p : B × B, F.queryCount (hid p.1 p.2) (seed p.1) ∂P.prod P := by
    rw [lintegral_adaptive_unexposed_replacement ν seen hSeen (fun x y h => (hSt x y h).1) N₁ hN]
    apply lintegral_congr
    intro p
    unfold N₁ hid
    rw [(hK' p).2]
  have hHit : P E=(P.prod P) {p : B × B | test (seen p.1) p.2 (F.result (hid p.1 p.2) (seed p.1))} := by
    rw [measure_adaptive_unexposed_replacement ν seen hSeen (fun x y h => (hSt x y h).1) E hE]
    congr 1
    ext p
    change test (seen (K p)) (K p) (F.result (oracle (K p)) (seed (K p))) ↔ _
    rw [(hK' p).2]
    exact hK'' p _
  change P E≤6*ρ*(∫⁻ x,N₁ x ∂P)+b
  rw [hHit,hCost]
  apply fresh_recognition_charged_to_actual_queries F seed P P ref hid W
    (fun x y o => test (seen x) y o)
  · exact fun _ _ _ H => not_not.1 H
  · exact hSlice
  · exact fun x q => hVis (seen x) x q
  · exact fun x o => hBlind (seen x) o
  · exact hQm
  · exact hHm
  · exact hY
  · exact le_rfl

end
end DiffusionLower.Revision20261203
