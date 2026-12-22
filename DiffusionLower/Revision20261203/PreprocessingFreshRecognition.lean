import DiffusionLower.Revision20261203.PreprocessingFreshAverage

/-! Fresh output blind recognition uses the true first-disagreement
probability. The public masked reference need not have any finite
expected cost, or even terminate on every saved state. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {S C Ω Q R O : Type*} [MeasurableSpace S] [MeasurableSpace C] [MeasurableSpace Ω]
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]

theorem public_reference_result_eq_when_no_hit
    (A : Algorithm Ω Q R O) (seed : Ω) (ref hid : Q → R) (W : Set Q)
    (hAgree : ∀ q ∉ W, hid q=ref q)
    (hNo : ¬∃ i, A.Active ref seed i ∧ A.nthQuery ref seed i∈W) :
    A.result hid seed=A.result ref seed := by
  classical
  have h (i : ℕ) (hi : A.Active ref seed i) :
      ref (A.nthQuery ref seed i)=hid (A.nthQuery ref seed i) :=
    (hAgree _ (fun hw => hNo ⟨i,hi,hw⟩)).symm
  by_cases hr : A.Halts ref seed
  · exact (A.result_congr hr h).2.2
  · have hHalt : ¬A.Halts hid seed := by
      rintro ⟨n,hn⟩
      have hact (i : ℕ) : A.Active ref seed i := by
        intro j hj
        cases h' : A.stopped ref seed j
        · rfl
        · exact (hr ⟨j,h'⟩).elim
      exact hr ⟨n,(A.stopped_congr seed (fun i _ => h i (hact i)) (N:=n) (le_refl n)).trans hn⟩
    unfold Algorithm.result Algorithm.haltTime
    rw [dite_eq_right hr,dite_eq_right hHalt,Algorithm.transcript_zero,Algorithm.transcript_zero]

/-- Exact blind-recognition ledger after replenishing the independent
unexposed values. The conditioning variable may include the real observed
data, saved state, exposed books and the independent fresh random seed. -/
theorem fresh_recognition_charged_to_actual_queries
    (A : Algorithm Ω Q R O) (seed : S → Ω) (ν : Measure S) (τ : Measure C)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (ref : S → Q → R) (hid : S → C → Q → R) (W : S → C → Set Q)
    (Recognize : S → C → O → Prop)
    (hAgree : ∀ s c t, t ∉ W s c → hid s c t=ref s t)
    {ρ b q : ℝ≥0∞}
    (hMeas : ∀ s t, MeasurableSet {c | t ∈ W s c})
    (hVis : ∀ s t, τ {c | t ∈ W s c} ≤ ρ)
    (hBlind : ∀ s o, τ {c | Recognize s c o} ≤ b)
    (hJointCount : Measurable (fun p : S × C => A.queryCount (hid p.1 p.2) (seed p.1)))
    (hJointHit : MeasurableSet {p : S × C | ∃ i, A.Active (ref p.1) (seed p.1) i ∧
      A.nthQuery (ref p.1) (seed p.1) i ∈ W p.1 p.2})
    (hJointRecognition : MeasurableSet {p : S × C |
      Recognize p.1 p.2 (A.result (ref p.1) (seed p.1))})
    (hq : (∫⁻ p : S × C, A.queryCount (hid p.1 p.2) (seed p.1) ∂(ν.prod τ)) ≤ q) :
    (ν.prod τ) {p : S × C | Recognize p.1 p.2 (A.result (hid p.1 p.2) (seed p.1))} ≤ 6*ρ*q+b := by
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
  have hE : (ν.prod τ) E ≤ 6*ρ*q :=
    fresh_disagreement_average_charges_actual_count A seed ν τ ref hid W hAgree
      hMeas hVis hJointCount hJointHit hq
  have hF : (ν.prod τ) F ≤ b := by
    rw [Measure.prod_apply hJointRecognition]
    calc
      _ ≤ ∫⁻ _ : S, b ∂ν := lintegral_mono (fun s => hBlind s (A.result (ref s) (seed s)))
      _ = _ := by simp
  exact (measure_mono hSubset).trans ((measure_union_le _ _).trans (add_le_add hE hF))

end
end DiffusionLower.Revision20261203
