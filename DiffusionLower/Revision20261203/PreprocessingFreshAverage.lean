import DiffusionLower.Revision20261203.PreprocessingFreshCount
import Mathlib.MeasureTheory.Measure.Prod

/-! Condition first on the saved state and the fresh seed. Once an
independent latent array has been replenished, average the *actual* fresh
query count, not the count of the possibly divergent public reference. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

variable {S C Ω Q R O : Type*} [MeasurableSpace S] [MeasurableSpace C] [MeasurableSpace Ω]
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]

theorem fresh_disagreement_average_charges_actual_count
    (A : Algorithm Ω Q R O) (seed : S → Ω) (ν : Measure S) (τ : Measure C)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (ref : S → Q → R) (hid : S → C → Q → R) (W : S → C → Set Q)
    (hAgree : ∀ s c t, t ∉ W s c → hid s c t=ref s t)
    {ρ : ℝ≥0∞}
    (hMeas : ∀ s t, MeasurableSet {c | t ∈ W s c})
    (hVis : ∀ s t, τ {c | t ∈ W s c} ≤ ρ)
    (hJointCount : Measurable (fun p : S × C => A.queryCount (hid p.1 p.2) (seed p.1)))
    (hJointHit : MeasurableSet {p : S × C | ∃ i, A.Active (ref p.1) (seed p.1) i ∧
      A.nthQuery (ref p.1) (seed p.1) i ∈ W p.1 p.2})
    {q : ℝ≥0∞} (hq : (∫⁻ p : S × C, A.queryCount (hid p.1 p.2) (seed p.1) ∂(ν.prod τ)) ≤ q) :
    (ν.prod τ) {p : S × C | ∃ i, A.Active (ref p.1) (seed p.1) i ∧
      A.nthQuery (ref p.1) (seed p.1) i ∈ W p.1 p.2} ≤ 6*ρ*q := by
  rw [Measure.prod_apply hJointHit]
  have hI : Measurable (fun s => ∫⁻ c, A.queryCount (hid s c) (seed s) ∂τ) :=
    Measurable.lintegral_prod_right' hJointCount
  calc
    _ ≤ ∫⁻ s, (6*ρ)*(∫⁻ c, A.queryCount (hid s c) (seed s) ∂τ) ∂ν := by
      apply lintegral_mono
      intro s
      have hCount : Measurable (fun c => A.queryCount (hid s c) (seed s)) :=
        hJointCount.comp (measurable_const.prodMk measurable_id)
      exact fresh_disagreement_le_six_visibility_times_true_cost A (seed s) τ
        (ref s) (hid s) (W s) (hMeas s) (hAgree s) (hVis s) hCount le_rfl
    _ = (6*ρ)*(∫⁻ p : S × C, A.queryCount (hid p.1 p.2) (seed p.1) ∂(ν.prod τ)) := by
      rw [lintegral_const_mul _ hI,← lintegral_prod _ hJointCount.aemeasurable]
    _ ≤ _ := mul_le_mul' le_rfl hq

end
end DiffusionLower.Revision20261203
