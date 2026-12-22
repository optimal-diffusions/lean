import DiffusionLower.Revision20261203.PreprocessingSignRecognition
import DiffusionLower.Revision20261203.PreprocessingExactCap

/-! A deterministic measurable decoder after genuine Gaussian smoothing.
An arbitrary fallback handles ties without affecting the stated bound. -/

open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {d : ℕ} {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

def nearestDecoder (z : J → Euc d) (j₀ : J) (x : Euc d) : J := by
  classical
  exact if h : ∃ j, x ∈ strictNearestRegion z j then Classical.choose h else j₀

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem nearestDecoder_on_strict (z : J → Euc d) (j₀ j : J) (x : Euc d)
    (hx : x ∈ strictNearestRegion z j) : nearestDecoder z j₀ x=j := by
  classical
  have h : ∃ i, x ∈ strictNearestRegion z i := ⟨j,hx⟩
  unfold nearestDecoder
  rw [dite_eq_left h]
  by_contra! H
  have hA := Classical.choose_spec h
  exact lt_asymm (hA j (Ne.symm H)) (hx (Classical.choose h) H)

omit [MeasurableSingletonClass J] in
theorem nearestDecoder_measurable (z : J → Euc d) (j₀ : J) :
    Measurable (nearestDecoder z j₀) := by
  classical
  apply measurable_to_countable'
  intro j
  have hEq : {x | nearestDecoder z j₀ x=j} = strictNearestRegion z j ∪
      if j₀=j then (⋃ i, strictNearestRegion z i)ᶜ else ∅ := by
    ext x
    by_cases h : ∃ i, x ∈ strictNearestRegion z i
    · obtain ⟨i,hi⟩ := h
      have hUnion : x ∈ ⋃ i, strictNearestRegion z i := mem_iUnion.2 ⟨i,hi⟩
      have hNot : x ∉ (if j₀=j then (⋃ i, strictNearestRegion z i)ᶜ else ∅) := by
        split_ifs <;> simp_all
      have hEq := nearestDecoder_on_strict z j₀ i x hi
      change nearestDecoder z j₀ x=j ↔ _
      rw [hEq,mem_union,or_iff_left hNot]
      constructor
      · rintro rfl
        exact hi
      · intro hx
        exact hEq.symm.trans (nearestDecoder_on_strict z j₀ j x hx)
    · have hNot : x ∉ strictNearestRegion z j := fun hx => h ⟨j,hx⟩
      have hNon (i : J) : x ∉ strictNearestRegion z i := fun hx => h ⟨i,hx⟩
      have hD : nearestDecoder z j₀ x=j₀ := by unfold nearestDecoder; rw [dite_eq_right h]
      change nearestDecoder z j₀ x=j ↔ _
      rw [hD,mem_union,or_iff_right hNot]
      split_ifs with hJ <;> simp [hJ,hNon]
  change MeasurableSet {x | nearestDecoder z j₀ x=j}
  rw [hEq]
  refine (strictNearestRegion_measurable z j).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion (strictNearestRegion_measurable z)).compl
  · exact MeasurableSet.empty

/-- Data processing with the literal independent Gaussian terminal
experiment. The bound is uniform over all mixing weights. -/
theorem nearestDecoder_terminal_totalVariation (P : Measure J) [IsProbabilityMeasure P]
    (z : J → Euc d) (j₀ : J) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ i j, i ≠ j → δ*d ≤ ‖z i-z j‖^2) :
    let hZ : Measurable z := measurable_of_countable z
    let _ : IsProbabilityMeasure (P.map z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
    let _ : IsProbabilityMeasure (smoothed (P.map z) δ) := isProbabilityMeasure_smoothed _ _
    let _ : IsProbabilityMeasure ((smoothed (P.map z) δ).map (nearestDecoder z j₀)) :=
      (Measure.isProbabilityMeasure_map_iff (nearestDecoder_measurable z j₀).aemeasurable).2 inferInstance
    totalVariationDistance P ((smoothed (P.map z) δ).map (nearestDecoder z j₀)) ≤
       Fintype.card J * Real.exp (-(d:ℝ)/8) := by
  intro hZ _ _ _
  let f := fun p : J × Euc d => z p.1+Real.sqrt δ • p.2
  have hS : Measurable (fun p : J × Euc d => Real.sqrt δ • p.2) := by
    exact (continuous_const_smul _).measurable.comp measurable_snd
  have hf : Measurable f := (hZ.comp measurable_fst).add hS
  let D := nearestDecoder z j₀
  have hD := nearestDecoder_measurable z j₀
  let ν := P.prod (stdGaussian (Euc d))
  let B := {p : J × Euc d | f p ∉ strictNearestRegion z p.1}
  have hB : MeasurableSet B := by
    have h : B = ⋃ i : J, {p : J × Euc d | p.1=i} ∩ f ⁻¹' (strictNearestRegion z i)ᶜ := by
      ext p
      simp [B]
    rw [h]
    exact MeasurableSet.iUnion (fun i => (measurableSet_eq.preimage measurable_fst).inter
      ((strictNearestRegion_measurable z i).compl.preimage hf))
  have hEq : ∀ p ∉ B, p.1 = (D ∘ f) p := by
    intro p hp
    have hp' : f p ∈ strictNearestRegion z p.1 := not_not.mp hp
    exact (nearestDecoder_on_strict z j₀ p.1 (f p) hp').symm
  let _ : IsProbabilityMeasure (ν.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (ν.map (D ∘ f)) :=
    (Measure.isProbabilityMeasure_map_iff (hD.comp hf).aemeasurable).2 inferInstance
  have hCou : totalVariationDistance (ν.map Prod.fst) (ν.map (D ∘ f)) ≤ ν.real B :=
    tv_of_same_seed_disagreement ν Prod.fst (D ∘ f) measurable_fst (hD.comp hf) hEq
  have hL : ν.map Prod.fst=P := by simp [ν]
  have hR : ν.map (D ∘ f)=(smoothed (P.map z) δ).map D := by
    unfold smoothed
    rw [← show (stdGaussian (Euc d)).map id=stdGaussian (Euc d) from Measure.map_id,
      Measure.map_prod_map P _ hZ measurable_id,
      Measure.map_map (by fun_prop) (hZ.prodMap measurable_id)]
    change ν.map (D ∘ f) = (ν.map f).map D
    rw [Measure.map_map hD hf]
  have hRisk : ν B ≤ (Fintype.card J:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(d:ℝ)/8)) := by
    change (P.prod (stdGaussian (Euc d))) B ≤ _
    rw [Measure.prod_apply hB]
    calc
      _ ≤ ∫⁻ _ : J, (Fintype.card J:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(d:ℝ)/8)) ∂P := by
        apply lintegral_mono
        intro i
        have h := strictNearestRegion_gaussian_error z hδ hSep i
        rw [smoothed_dirac,Measure.map_apply (by fun_prop) (strictNearestRegion_measurable z i).compl] at h
        exact h
      _ = _ := by simp
  have hScope (P' T' : Measure J) [IsProbabilityMeasure P'] [IsProbabilityMeasure T']
      (hp : P'=P) (ht : T'=(smoothed (P.map z) δ).map D) :
      totalVariationDistance P' T' = totalVariationDistance P ((smoothed (P.map z) δ).map D) := by
    subst P'
    subst T'
    rfl
  rw [hScope _ _ hL hR] at hCou
  apply hCou.trans
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).2 hRisk |>.trans_eq
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)]

end
end DiffusionLower.Revision20261203
