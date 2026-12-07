import DiffusionLower.Model.Measurability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Output mass before discovery

Source: `main_lower.tex`, Lemma `lem:reference-mass`, Section 2.3, equation
`eq:reference-output-mass`.

A random construction supplies a hidden field `hid c` that agrees with a fixed
reference field `ref` outside a set `W c` of queries, and an output event `Γ c`.
Running the algorithm from the same private seed on the two fields, the two
executions coincide until a reference query falls in `W c`.  A union bound along
the reference execution costs at most `ρ` per query, so the hidden output mass on
`Γ c` is at most `ρ` times the reference expected query count, plus the
unconditional probability `u` that an independent output hits the event.

The queries, the noise variances and the stopping rule are unrestricted, so the
bound covers adaptive executions with random stopping.
-/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower

variable {Ω Qy R O C : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Qy] [MeasurableSpace R] [MeasurableSpace O]
  [MeasurableSpace C]

namespace Algorithm

variable (A : Algorithm Ω Qy R O)

/-- The uniform expected number of score evaluations on one input, `eq:risk`. -/
noncomputable def expectedCount (f : Qy → R) (μ : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, A.queryCount f ω ∂μ

theorem queryCount_eq_indicator (f : Qy → R) (ω : Ω) :
    A.queryCount f ω = ∑' n : ℕ, Set.indicator {ω | A.Active f ω n} 1 ω := by
  classical
  rw [queryCount]
  refine tsum_congr fun n => ?_
  by_cases h : A.Active f ω n <;> simp [h, Set.indicator]

theorem expectedCount_eq_tsum {f : Qy → R} (hf : Measurable f) (μ : Measure Ω) :
    A.expectedCount f μ = ∑' n : ℕ, μ {ω | A.Active f ω n} := by
  classical
  rw [expectedCount]
  simp_rw [A.queryCount_eq_indicator f]
  rw [lintegral_tsum fun n =>
    ((measurable_one.indicator (A.measurableSet_active' hf n)).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator_one (A.measurableSet_active' hf n)]

/-- **Lemma `lem:reference-mass`.** -/
theorem reference_output_mass
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]
    {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {W : C → Set Qy} (hW : MeasurableSet {p : C × Qy | p.2 ∈ W p.1})
    {Γ : C → Set O} (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, hid c q = ref q)
    {ρ u : ℝ≥0∞}
    (hρ : ∀ q : Qy, ν {c | q ∈ W c} ≤ ρ)
    (hu : ∀ o : O, ν {c | o ∈ Γ c} ≤ u)
    (hhalt : μ {ω : Ω | A.Halts ref ω}ᶜ = 0) :
    (ν.prod μ) {p : C × Ω | A.result (hid p.1) p.2 ∈ Γ p.1}
      ≤ ρ * A.expectedCount ref μ + u := by
  classical
  -- the three sets covering the hidden hit event
  set bad : ℕ → Set (C × Ω) := fun i =>
    {p : C × Ω | A.Active ref p.2 i} ∩ {p : C × Ω | A.nthQuery ref p.2 i ∈ W p.1} with hbad
  set E : Set (C × Ω) := ⋃ i, bad i with hE
  set N : Set (C × Ω) := {p : C × Ω | A.Halts ref p.2}ᶜ with hN
  set T : Set (C × Ω) := {p : C × Ω | A.result ref p.2 ∈ Γ p.1} with hT
  have hmeas_bad : ∀ i, MeasurableSet (bad i) := by
    intro i
    refine MeasurableSet.inter ?_ ?_
    · exact measurable_snd (A.measurableSet_active' href i)
    · exact (measurable_fst.prodMk ((A.measurable_nthQuery' href i).comp measurable_snd)) hW
  have hmeas_N : MeasurableSet N :=
    (measurable_snd (A.measurableSet_halts' href)).compl
  have hmeas_T : MeasurableSet T :=
    (measurable_fst.prodMk ((A.measurable_result' href).comp measurable_snd)) hΓ
  have hmeas_S : MeasurableSet {p : C × Ω | A.result (hid p.1) p.2 ∈ Γ p.1} :=
    (measurable_fst.prodMk (A.measurable_result hhid)) hΓ
  -- the covering
  have hcover : {p : C × Ω | A.result (hid p.1) p.2 ∈ Γ p.1} ⊆ E ∪ N ∪ T := by
    intro p hp
    by_cases hNp : p ∈ N
    · exact Or.inl (Or.inr hNp)
    by_cases hEp : p ∈ E
    · exact Or.inl (Or.inl hEp)
    refine Or.inr ?_
    have hhalts : A.Halts ref p.2 := by simpa [hN] using hNp
    have hfields : ∀ i, A.Active ref p.2 i →
        ref (A.nthQuery ref p.2 i) = hid p.1 (A.nthQuery ref p.2 i) := by
      intro i hact
      have hnot : A.nthQuery ref p.2 i ∉ W p.1 := by
        intro hc
        exact hEp (Set.mem_iUnion.mpr ⟨i, ⟨hact, hc⟩⟩)
      exact (hagree p.1 _ hnot).symm
    have := (A.result_congr hhalts hfields).2.2
    simpa [hT, this] using hp
  -- the three bounds
  have hNzero : (ν.prod μ) N = 0 := by
    have : N = (Set.univ : Set C) ×ˢ {ω : Ω | A.Halts ref ω}ᶜ := by
      ext p; simp [hN]
    rw [this, Measure.prod_prod, hhalt, mul_zero]
  have hTle : (ν.prod μ) T ≤ u := by
    rw [Measure.prod_apply_symm hmeas_T]
    calc ∫⁻ ω, ν ((fun c => (c, ω)) ⁻¹' T) ∂μ
        ≤ ∫⁻ _ : Ω, u ∂μ := by
          refine lintegral_mono fun ω => ?_
          exact hu (A.result ref ω)
      _ = u := by simp
  have hbadle : ∀ i, (ν.prod μ) (bad i) ≤ ρ * μ {ω : Ω | A.Active ref ω i} := by
    intro i
    rw [Measure.prod_apply_symm (hmeas_bad i)]
    have hsec : ∀ ω : Ω, ν ((fun c => (c, ω)) ⁻¹' bad i)
        ≤ Set.indicator {ω : Ω | A.Active ref ω i} (fun _ => ρ) ω := by
      intro ω
      by_cases hact : A.Active ref ω i
      · have : (fun c => (c, ω)) ⁻¹' bad i = {c | A.nthQuery ref ω i ∈ W c} := by
          ext c; simp [hbad, hact]
        rw [this, Set.indicator_of_mem hact]
        exact hρ _
      · have : (fun c => (c, ω)) ⁻¹' bad i = ∅ := by
          ext c; simp [hbad, hact]
        rw [this, Set.indicator_of_notMem hact]
        simp
    calc ∫⁻ ω, ν ((fun c => (c, ω)) ⁻¹' bad i) ∂μ
        ≤ ∫⁻ ω, Set.indicator {ω : Ω | A.Active ref ω i} (fun _ => ρ) ω ∂μ :=
          lintegral_mono hsec
      _ = ρ * μ {ω : Ω | A.Active ref ω i} := by
          rw [lintegral_indicator_const (A.measurableSet_active' href i)]
  have hEle : (ν.prod μ) E ≤ ρ * A.expectedCount ref μ := by
    calc (ν.prod μ) E ≤ ∑' i, (ν.prod μ) (bad i) := measure_iUnion_le _
      _ ≤ ∑' i, ρ * μ {ω : Ω | A.Active ref ω i} := ENNReal.tsum_le_tsum hbadle
      _ = ρ * ∑' i, μ {ω : Ω | A.Active ref ω i} := ENNReal.tsum_mul_left
      _ = ρ * A.expectedCount ref μ := by rw [A.expectedCount_eq_tsum href]
  calc (ν.prod μ) {p : C × Ω | A.result (hid p.1) p.2 ∈ Γ p.1}
      ≤ (ν.prod μ) (E ∪ N ∪ T) := measure_mono hcover
    _ ≤ (ν.prod μ) (E ∪ N) + (ν.prod μ) T := measure_union_le _ _
    _ ≤ ((ν.prod μ) E + (ν.prod μ) N) + (ν.prod μ) T := by
        gcongr; exact measure_union_le _ _
    _ = (ν.prod μ) E + (ν.prod μ) T := by rw [hNzero, add_zero]
    _ ≤ ρ * A.expectedCount ref μ + u := add_le_add hEle hTle

end Algorithm

end DiffusionLower
