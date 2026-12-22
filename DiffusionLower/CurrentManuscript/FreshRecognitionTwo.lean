import DiffusionLower.CurrentManuscript.FreshDisagreement
import DiffusionLower.Revision20261203.PreprocessingFreshRecognition

/-! The exact factor-two coupling survives averaging over all saved history and fresh seeds. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
variable {S C Ω Q R O : Type*} [MeasurableSpace S] [MeasurableSpace C] [MeasurableSpace Ω]
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]

theorem fresh_disagreement_average_two
    (A : Algorithm Ω Q R O) (seed : S → Ω) (ν : Measure S) (τ : Measure C)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (ref : S → Q → R) (hid : S → C → Q → R) (W : S → C → Set Q)
    (hAgree : ∀ s c t, t ∉ W s c → hid s c t=ref s t)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hMeas : ∀ s t, MeasurableSet {c | t ∈ W s c})
    (hVis : ∀ s t, τ {c | t ∈ W s c} ≤ ENNReal.ofReal ρ)
    (hJointCount : Measurable (fun p : S × C => A.queryCount (hid p.1 p.2) (seed p.1)))
    (hJointHit : MeasurableSet {p : S × C | ∃ i, A.Active (ref p.1) (seed p.1) i ∧
      A.nthQuery (ref p.1) (seed p.1) i ∈ W p.1 p.2})
    {q : ℝ≥0∞} (hq : (∫⁻ p : S × C, A.queryCount (hid p.1 p.2) (seed p.1) ∂(ν.prod τ)) ≤ q) :
    (ν.prod τ) {p : S × C | ∃ i, A.Active (ref p.1) (seed p.1) i ∧
      A.nthQuery (ref p.1) (seed p.1) i ∈ W p.1 p.2} ≤ ENNReal.ofReal (2*ρ)*q := by
  rw [Measure.prod_apply hJointHit]
  have hI : Measurable (fun s => ∫⁻ c, A.queryCount (hid s c) (seed s) ∂τ) :=
    Measurable.lintegral_prod_right' hJointCount
  calc
    _ ≤ ∫⁻ s, (ENNReal.ofReal (2*ρ))*(∫⁻ c, A.queryCount (hid s c) (seed s) ∂τ) ∂ν := by
      apply lintegral_mono
      intro s
      exact fresh_disagreement_le_two_visibility_times_true_cost A (seed s) τ
        (ref s) (hid s) (W s) (hMeas s) (hAgree s) hρ (hVis s)
    _ = (ENNReal.ofReal (2*ρ))*(∫⁻ p : S × C, A.queryCount (hid p.1 p.2) (seed p.1) ∂(ν.prod τ)) := by
      rw [lintegral_const_mul _ hI,← lintegral_prod _ hJointCount.aemeasurable]
    _ ≤ _ := mul_le_mul' le_rfl hq


theorem fresh_recognition_two
    (A : Algorithm Ω Q R O) (seed : S → Ω) (ν : Measure S) (τ : Measure C)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (ref : S → Q → R) (hid : S → C → Q → R) (W : S → C → Set Q)
    (Recognize : S → C → O → Prop)
    (hAgree : ∀ s c t, t ∉ W s c → hid s c t=ref s t)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {b q : ℝ≥0∞}
    (hMeas : ∀ s t, MeasurableSet {c | t ∈ W s c})
    (hVis : ∀ s t, τ {c | t ∈ W s c} ≤ ENNReal.ofReal ρ)
    (hBlind : ∀ s o, τ {c | Recognize s c o} ≤ b)
    (hJointCount : Measurable (fun p : S × C => A.queryCount (hid p.1 p.2) (seed p.1)))
    (hJointHit : MeasurableSet {p : S × C | ∃ i, A.Active (ref p.1) (seed p.1) i ∧
      A.nthQuery (ref p.1) (seed p.1) i ∈ W p.1 p.2})
    (hJointRecognition : MeasurableSet {p : S × C |
      Recognize p.1 p.2 (A.result (ref p.1) (seed p.1))})
    (hq : (∫⁻ p : S × C, A.queryCount (hid p.1 p.2) (seed p.1) ∂(ν.prod τ)) ≤ q) :
    (ν.prod τ) {p : S × C | Recognize p.1 p.2 (A.result (hid p.1 p.2) (seed p.1))} ≤ ENNReal.ofReal (2*ρ)*q+b := by
  classical
  let E := {p : S × C | ∃ i, A.Active (ref p.1) (seed p.1) i ∧
    A.nthQuery (ref p.1) (seed p.1) i ∈ W p.1 p.2}
  let F := {p : S × C | Recognize p.1 p.2 (A.result (ref p.1) (seed p.1))}
  have hSubset : {p : S × C | Recognize p.1 p.2 (A.result (hid p.1 p.2) (seed p.1))} ⊆ E ∪ F := by
    intro p hp
    by_cases h : p∈E
    · exact Or.inl h
    · apply Or.inr
      have he := public_reference_result_eq_when_no_hit A (seed p.1) (ref p.1) (hid p.1 p.2)
        (W p.1 p.2) (hAgree p.1 p.2) h
      change Recognize p.1 p.2 (A.result (ref p.1) (seed p.1))
      exact he ▸ hp
  have hE : (ν.prod τ) E ≤ ENNReal.ofReal (2*ρ)*q :=
    fresh_disagreement_average_two A seed ν τ ref hid W hAgree hρ
      hMeas hVis hJointCount hJointHit hq
  have hF : (ν.prod τ) F ≤ b := by
    rw [Measure.prod_apply hJointRecognition]
    calc
      _ ≤ ∫⁻ _ : S, b ∂ν := lintegral_mono (fun s => hBlind s (A.result (ref s) (seed s)))
      _ = _ := by simp
  exact (measure_mono hSubset).trans ((measure_union_le _ _).trans (add_le_add hE hF))


end DiffusionLower.CurrentManuscript
