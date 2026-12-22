import DiffusionLower.CurrentManuscript.OrdinaryAverages

/-! The actual first-different-reply event along the reference execution,
and the ordinary averaged TV coupling estimate. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Algorithm

variable {Ω Qy R O C : Type*} [MeasurableSpace Ω] [MeasurableSpace Qy]
  [MeasurableSpace R] [MeasurableSpace O] [MeasurableSpace C]

def referenceReplyDiscrepancy (A : Algorithm Ω Qy R O) (ref : Qy → R)
    (hid : C → Qy → R) : Set (C × Ω) :=
  ⋃ n : ℕ, {p | A.Active ref p.2 n ∧
    hid p.1 (A.nthQuery ref p.2 n) ≠ ref (A.nthQuery ref p.2 n)}

theorem measurableSet_referenceReplyDiscrepancy [MeasurableEq R]
    (A : Algorithm Ω Qy R O) {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2) :
    MeasurableSet (A.referenceReplyDiscrepancy ref hid) := by
  apply MeasurableSet.iUnion
  intro n
  have hq : Measurable (fun p : C × Ω => A.nthQuery ref p.2 n) :=
    (A.measurable_nthQuery' href n).comp measurable_snd
  exact (measurable_snd (A.measurableSet_active' href n)).inter
    (measurableSet_eq_fun (hhid.comp (measurable_fst.prodMk hq)) (href.comp hq)).compl

theorem referenceReplyDiscrepancy_measure_le [MeasurableEq R]
    (A : Algorithm Ω Qy R O) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure C} [IsProbabilityMeasure ν] {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (_hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {W : C → Set Qy} (hW : MeasurableSet {p : C × Qy | p.2 ∈ W p.1})
    (hagree : ∀ c, ∀ q ∉ W c, hid c q = ref q)
    {ρ : ℝ≥0∞} (hρ : ∀ q, ν {c | q ∈ W c} ≤ ρ) :
    (ν.prod μ) (A.referenceReplyDiscrepancy ref hid) ≤ ρ*A.expectedCount ref μ := by
  let B : ℕ → Set (C × Ω) := fun n =>
    {p | A.Active ref p.2 n} ∩ {p | A.nthQuery ref p.2 n ∈ W p.1}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (measurable_snd (A.measurableSet_active' href n)).inter
      ((measurable_fst.prodMk ((A.measurable_nthQuery' href n).comp measurable_snd)) hW)
  have hsub : A.referenceReplyDiscrepancy ref hid ⊆ ⋃ n, B n := by
    intro p hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion.mpr ⟨n, hn.1, ?_⟩
    by_contra hnot
    exact hn.2 (hagree p.1 _ hnot)
  have hb (n : ℕ) : (ν.prod μ) (B n) ≤ ρ*μ {ω | A.Active ref ω n} := by
    rw [Measure.prod_apply_symm (hB n)]
    have hsec (ω : Ω) : ν ((Prod.mk · ω) ⁻¹' B n) ≤
        Set.indicator {ω | A.Active ref ω n} (fun _ => ρ) ω := by
      by_cases hact : A.Active ref ω n
      · have he : (Prod.mk · ω) ⁻¹' B n = {c | A.nthQuery ref ω n ∈ W c} := by
          ext c
          simp only [B, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hact, true_and]
        rw [he, Set.indicator_of_mem hact]
        exact hρ _
      · have he : (Prod.mk · ω) ⁻¹' B n = ∅ := by
          ext c
          simp only [B, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hact,
            false_and, Set.mem_empty_iff_false]
        rw [he, measure_empty, Set.indicator_of_notMem hact]
    apply (lintegral_mono hsec).trans_eq
    exact lintegral_indicator_const (A.measurableSet_active' href n) ρ
  calc
    _ ≤ (ν.prod μ) (⋃ n, B n) := measure_mono hsub
    _ ≤ ∑' n, (ν.prod μ) (B n) := measure_iUnion_le _
    _ ≤ ∑' n, ρ*μ {ω | A.Active ref ω n} := ENNReal.tsum_le_tsum hb
    _ = ρ*∑' n, μ {ω | A.Active ref ω n} := ENNReal.tsum_mul_left
    _ = _ := by rw [A.expectedCount_eq_tsum href]

omit [MeasurableSpace C] in
theorem result_eq_of_not_referenceReplyDiscrepancy (A : Algorithm Ω Qy R O)
    {ref : Qy → R} {hid : C → Qy → R} {c : C} {ω : Ω}
    (hhalt : A.Halts ref ω) (hnot : (c,ω) ∉ A.referenceReplyDiscrepancy ref hid) :
    A.result (hid c) ω = A.result ref ω := by
  have hagree (n : ℕ) (hact : A.Active ref ω n) :
      ref (A.nthQuery ref ω n) = hid c (A.nthQuery ref ω n) := by
    by_contra hn
    exact hnot (Set.mem_iUnion.mpr ⟨n, hact, Ne.symm hn⟩)
  exact (A.result_congr hhalt hagree).2.2

end DiffusionLower.Algorithm

namespace DiffusionLower.CurrentManuscript

theorem totalVariation_map_le_badSet {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z Z' : Ω → O)
    (hZ : Measurable Z) (hZ' : Measurable Z') (D : Set Ω)
    (hagree : ∀ ω ∉ D, Z ω = Z' ω) :
    letI := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
    letI := (Measure.isProbabilityMeasure_map_iff hZ'.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
    totalVariationDistance (μ.map Z) (μ.map Z') ≤ μ.real D := by
  apply totalVariationDistance_le_of_forall
  intro E hE
  simp only [Measure.real, Measure.map_apply hZ hE, Measure.map_apply hZ' hE]
  change |μ.real (Z ⁻¹' E)-μ.real (Z' ⁻¹' E)| ≤ μ.real D
  have hsub : Z ⁻¹' E ⊆ (Z' ⁻¹' E) ∪ D := by
    intro ω hω
    by_cases hD : ω ∈ D
    · exact Or.inr hD
    · apply Or.inl
      change Z' ω ∈ E
      change Z ω ∈ E at hω
      rwa [hagree ω hD] at hω
  have hsub' : Z' ⁻¹' E ⊆ (Z ⁻¹' E) ∪ D := by
    intro ω hω
    by_cases hD : ω ∈ D
    · exact Or.inr hD
    · apply Or.inl
      change Z ω ∈ E
      change Z' ω ∈ E at hω
      rwa [← hagree ω hD] at hω
  have h1 := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := μ) hsub' (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DiffusionLower.CurrentManuscript

namespace DiffusionLower.Algorithm

variable {Ω Qy R O C : Type*} [MeasurableSpace Ω] [MeasurableSpace Qy]
  [MeasurableSpace R] [MeasurableSpace O] [MeasurableSpace C]

theorem reference_ordinary_tv_coupling [MeasurableEq R]
    [MeasurableSpace.CountableOrCountablyGenerated C O]
    (A : Algorithm Ω Qy R O) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure C} [IsProbabilityMeasure ν] {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {W : C → Set Qy} (hW : MeasurableSet {p : C × Qy | p.2 ∈ W p.1})
    (hagree : ∀ c, ∀ q ∉ W c, hid c q = ref q)
    {ρ : ℝ≥0∞} (hρ : ∀ q, ν {c | q ∈ W c} ≤ ρ)
    (hhalt : μ {ω | A.Halts ref ω}ᶜ = 0) :
    letI := (Measure.isProbabilityMeasure_map_iff (A.measurable_result' href).aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure μ)
    (∫ c, totalVariationDistance (A.hiddenOutputKernel μ hid hhid c)
        (μ.map (A.result ref)) ∂ν) ≤
      (∫ c, μ.real ((Prod.mk c) ⁻¹' A.referenceReplyDiscrepancy ref hid) ∂ν) ∧
    ENNReal.ofReal (∫ c, μ.real ((Prod.mk c) ⁻¹' A.referenceReplyDiscrepancy ref hid) ∂ν) =
      (ν.prod μ) (A.referenceReplyDiscrepancy ref hid) ∧
    (ν.prod μ) (A.referenceReplyDiscrepancy ref hid) ≤ ρ*A.expectedCount ref μ := by
  let E := A.referenceReplyDiscrepancy ref hid
  have hE : MeasurableSet E := A.measurableSet_referenceReplyDiscrepancy href hhid
  have hm : Measurable (fun c => μ.real ((Prod.mk c) ⁻¹' E)) :=
    (measurable_measure_prodMk_left (ν := μ) hE).ennreal_toReal
  have hi : Integrable (fun c => μ.real ((Prod.mk c) ⁻¹' E)) ν := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [] with c
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hp : IsProbabilityMeasure (μ.map (A.result ref)) :=
    (Measure.isProbabilityMeasure_map_iff (A.measurable_result' href).aemeasurable).mpr inferInstance
  let := hp
  have hitv := Revision20261203.integrable_conditional_TV_kernel ν
    (A.hiddenOutputKernel μ hid hhid) (Kernel.const C (μ.map (A.result ref)))
  have hpoint (c : C) : totalVariationDistance (A.hiddenOutputKernel μ hid hhid c)
      (μ.map (A.result ref)) ≤ μ.real ((Prod.mk c) ⁻¹' E) := by
    have hc : Measurable (hid c) := hhid.comp
      (show Measurable (fun q : Qy => (c,q)) from measurable_const.prodMk measurable_id)
    let D := ((Prod.mk c) ⁻¹' E) ∪ {ω | A.Halts ref ω}ᶜ
    have heq (ω : Ω) (hnot : ω ∉ D) : A.result (hid c) ω = A.result ref ω := by
      have hnoE : (c,ω) ∉ E := fun h => hnot (Or.inl h)
      have hhalts : A.Halts ref ω := by
        by_contra hh
        exact hnot (Or.inr hh)
      exact A.result_eq_of_not_referenceReplyDiscrepancy hhalts hnoE
    have hdist := CurrentManuscript.totalVariation_map_le_badSet μ
      (A.result (hid c)) (A.result ref) (A.measurable_result' hc) (A.measurable_result' href) D heq
    apply hdist.trans
    have hn : μ.real {ω | A.Halts ref ω}ᶜ = 0 := by rw [Measure.real, hhalt, ENNReal.toReal_zero]
    exact (measureReal_union_le _ _).trans_eq (by rw [hn, add_zero])
  refine ⟨integral_mono hitv hi hpoint, ?_, A.referenceReplyDiscrepancy_measure_le href hhid hW hagree hρ⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => measureReal_nonneg),
    Measure.prod_apply hE]
  apply lintegral_congr
  intro c
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end DiffusionLower.Algorithm
