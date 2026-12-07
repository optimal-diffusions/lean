import DiffusionLower.Reduction.ReferenceMass
import DiffusionLower.Reduction.EventKL
import SqrtDiffusion.Probability.TotalVariation
import Mathlib.MeasureTheory.Integral.Average

/-!
# From undiscovered mass to sampling error

Source: `main_lower.tex`, Corollary `lem:reference-kl`, Section 2.3.

If every hidden target puts mass at least `a` on its private event, while the
averaged output mass on that event is at most `a/2`, then some hidden input
forces relative entropy of order `a` in either direction.  The first moment
method supplies one construction whose output mass is below the average, and
`event_mass_le_klDiv` converts the mass deficit into relative entropy.

Since the uniform risks `r_→` and `r_←` of `eq:risk` are suprema over the
admissible class, a single such construction is enough; the source averages over
the construction instead, using joint convexity of the binary divergence.

The source constant is `c₀ = (1 - log 2)/2`; here it is `1/8`, which is what the
Donsker-Varadhan route at the test `±1_Γ` gives.  Both are absolute constants and
the hypothesis `b ≤ a/2` is the source hypothesis.
-/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace DiffusionLower

variable {Ω Qy R O C : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Qy] [MeasurableSpace R] [MeasurableSpace O]
  [MeasurableSpace C]

namespace Algorithm

variable (A : Algorithm Ω Qy R O)

/-- One construction whose output mass on its private event is at most the
average bound of `lem:reference-mass`.  The first moment method supplies it. -/
theorem exists_small_output_mass
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]
    {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {W : C → Set Qy} (hW : MeasurableSet {p : C × Qy | p.2 ∈ W p.1})
    {Γ : C → Set O} (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, hid c q = ref q)
    {ρ u : ℝ≥0∞}
    (hρ : ∀ q : Qy, ν {c | q ∈ W c} ≤ ρ)
    (hu : ∀ o : O, ν {c | o ∈ Γ c} ≤ u)
    (hhalt : μ {ω : Ω | A.Halts ref ω}ᶜ = 0)
    {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ρ * A.expectedCount ref μ + u ≤ ENNReal.ofReal b) :
    ∃ c : C, MeasurableSet (Γ c) ∧ Measurable (A.result (hid c)) ∧
      (μ.map (A.result (hid c))).real (Γ c) ≤ b := by
  classical
  set S : Set (C × Ω) := {p : C × Ω | A.result (hid p.1) p.2 ∈ Γ p.1} with hSdef
  have hmeas_S : MeasurableSet S :=
    (measurable_fst.prodMk (A.measurable_result hhid)) hΓ
  have hmass := A.reference_output_mass href hhid hW hΓ hagree hρ hu hhalt
  rw [Measure.prod_apply hmeas_S] at hmass
  have hsec : AEMeasurable (fun c => μ (Prod.mk c ⁻¹' S)) ν :=
    (measurable_measure_prodMk_left hmeas_S).aemeasurable
  obtain ⟨c, hc⟩ := exists_le_lintegral (μ := ν) hsec
  have hle : μ (Prod.mk c ⁻¹' S) ≤ ENNReal.ofReal b := le_trans hc (le_trans hmass hb)
  have hΓc : MeasurableSet (Γ c) := by
    have hsetc : Γ c = Prod.mk c ⁻¹' {p : C × O | p.2 ∈ Γ p.1} := by ext o; simp
    rw [hsetc]
    exact measurable_prodMk_left hΓ
  have hhidc : Measurable (hid c) :=
    hhid.comp (measurable_const.prodMk measurable_id : Measurable fun q : Qy => (c, q))
  have hresmeas : Measurable (A.result (hid c)) := A.measurable_result' hhidc
  refine ⟨c, hΓc, hresmeas, ?_⟩
  have hQ : (μ.map (A.result (hid c))) (Γ c) = μ (Prod.mk c ⁻¹' S) := by
    rw [Measure.map_apply hresmeas hΓc]
    rfl
  rw [Measure.real, hQ]
  exact ENNReal.toReal_le_of_le_ofReal hb0 hle

/-- **Corollary `lem:reference-kl`.**  Some hidden input forces relative entropy
at least `a/8` in both directions. -/
theorem reference_kl
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]
    {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {W : C → Set Qy} (hW : MeasurableSet {p : C × Qy | p.2 ∈ W p.1})
    {Γ : C → Set O} (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, hid c q = ref q)
    {ρ u : ℝ≥0∞}
    (hρ : ∀ q : Qy, ν {c | q ∈ W c} ≤ ρ)
    (hu : ∀ o : O, ν {c | o ∈ Γ c} ≤ u)
    (hhalt : μ {ω : Ω | A.Halts ref ω}ᶜ = 0)
    (P : C → Measure O) [∀ c, IsProbabilityMeasure (P c)]
    {a : ℝ} (ha : 0 ≤ a)
    (hPa : ∀ c, a ≤ (P c).real (Γ c))
    (hb : ρ * A.expectedCount ref μ + u ≤ ENNReal.ofReal (a / 2)) :
    ∃ c : C,
      ENNReal.ofReal (a / 8) ≤ klDiv (P c) (μ.map (A.result (hid c))) ∧
      ENNReal.ofReal (a / 8) ≤ klDiv (μ.map (A.result (hid c))) (P c) := by
  obtain ⟨c, hΓc, hresmeas, hQreal⟩ :=
    A.exists_small_output_mass href hhid hW hΓ hagree hρ hu hhalt (by linarith) hb
  have : IsProbabilityMeasure (μ.map (A.result (hid c))) :=
    (Measure.isProbabilityMeasure_map_iff hresmeas.aemeasurable).2 inferInstance
  exact ⟨c, event_mass_le_klDiv (P c) _ hΓc ha (hPa c) hQreal,
    event_mass_le_klDiv_symm (P c) _ hΓc ha (hPa c) hQreal⟩

/-- **Corollary `lem:reference-kl`, total variation form.** -/
theorem reference_tv
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]
    {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {W : C → Set Qy} (hW : MeasurableSet {p : C × Qy | p.2 ∈ W p.1})
    {Γ : C → Set O} (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, hid c q = ref q)
    {ρ u : ℝ≥0∞}
    (hρ : ∀ q : Qy, ν {c | q ∈ W c} ≤ ρ)
    (hu : ∀ o : O, ν {c | o ∈ Γ c} ≤ u)
    (hhalt : μ {ω : Ω | A.Halts ref ω}ᶜ = 0)
    (P : C → Measure O) [∀ c, IsProbabilityMeasure (P c)]
    {a b : ℝ} (hb0 : 0 ≤ b)
    (hPa : ∀ c, a ≤ (P c).real (Γ c))
    (hb : ρ * A.expectedCount ref μ + u ≤ ENNReal.ofReal b) :
    ∃ c : C, a - b ≤
      SqrtDiffusion.totalVariationDistance (P c) (μ.map (A.result (hid c))) := by
  obtain ⟨c, hΓc, hresmeas, hQreal⟩ :=
    A.exists_small_output_mass href hhid hW hΓ hagree hρ hu hhalt hb0 hb
  have : IsProbabilityMeasure (μ.map (A.result (hid c))) :=
    (Measure.isProbabilityMeasure_map_iff hresmeas.aemeasurable).2 inferInstance
  refine ⟨c, ?_⟩
  have hbd := SqrtDiffusion.abs_measureReal_sub_le_totalVariationDistance
    (P c) (μ.map (A.result (hid c))) (Γ c) hΓc
  have hsub : a - b ≤ (P c).real (Γ c) - (μ.map (A.result (hid c))).real (Γ c) := by
    have := hPa c; linarith
  exact le_trans hsub (le_trans (le_abs_self _) hbd)

end Algorithm

end DiffusionLower
