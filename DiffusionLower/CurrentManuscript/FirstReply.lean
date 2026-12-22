import DiffusionLower.CurrentManuscript.ReplyCoupling
import DiffusionLower.Model.PositiveQueries

/-! The least differing reference reply is the first differing reply of
the two coupled runs, with identical earlier queries and replies. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Algorithm

variable {Ω Qy R O C : Type*} [MeasurableSpace Ω] [MeasurableSpace Qy]
  [MeasurableSpace R] [MeasurableSpace O]

def FirstReplyDifference (A : Algorithm Ω Qy R O) (f g : Qy → R) (ω : Ω) (n : ℕ) : Prop :=
  A.Active f ω n ∧ A.Active g ω n ∧
    (∀ i ≤ n, A.transcript f ω i = A.transcript g ω i ∧
      A.nthQuery f ω i = A.nthQuery g ω i) ∧
    (∀ i < n, f (A.nthQuery f ω i) = g (A.nthQuery g ω i)) ∧
    f (A.nthQuery f ω n) ≠ g (A.nthQuery g ω n)

theorem referenceReplyDiscrepancy_iff_firstDifference
    (A : Algorithm Ω Qy R O) (ref : Qy → R) (hid : C → Qy → R) (c : C) (ω : Ω) :
    (c,ω) ∈ A.referenceReplyDiscrepancy ref hid ↔
      ∃ n, A.FirstReplyDifference ref (hid c) ω n := by
  classical
  constructor
  · intro h
    have hex : ∃ n, A.Active ref ω n ∧
        hid c (A.nthQuery ref ω n) ≠ ref (A.nthQuery ref ω n) := Set.mem_iUnion.mp h
    let n := Nat.find hex
    have hn : A.Active ref ω n ∧ hid c (A.nthQuery ref ω n) ≠ ref (A.nthQuery ref ω n) :=
      Nat.find_spec hex
    have hactive (i : ℕ) (hi : i ≤ n) : A.Active ref ω i := by
      intro j hj
      exact hn.1 j (hj.trans hi)
    have hbefore (i : ℕ) (hi : i < n) :
        ref (A.nthQuery ref ω i) = hid c (A.nthQuery ref ω i) := by
      have hmin := Nat.find_min hex hi
      by_contra hdiff
      exact hmin ⟨hactive i hi.le, Ne.symm hdiff⟩
    have htrans (i : ℕ) (hi : i ≤ n) :
        A.transcript ref ω i = A.transcript (hid c) ω i := A.transcript_congr ω hbefore i hi
    have hquery (i : ℕ) (hi : i ≤ n) :
        A.nthQuery ref ω i = A.nthQuery (hid c) ω i := by
      unfold nthQuery
      rw [htrans i hi]
    have hhidden : A.Active (hid c) ω n := by
      intro j hj
      rw [← A.stopped_congr ω hbefore hj]
      exact hn.1 j hj
    refine ⟨n, hn.1, hhidden, fun i hi => ⟨htrans i hi, hquery i hi⟩, ?_, ?_⟩
    · intro i hi
      rw [← hquery i hi.le]
      exact hbefore i hi
    · rw [← hquery n le_rfl]
      exact Ne.symm hn.2
  · rintro ⟨n, hact, _, hprefix, _, hdiff⟩
    have hq := (hprefix n le_rfl).2
    rw [← hq] at hdiff
    exact Set.mem_iUnion.mpr ⟨n, hact, Ne.symm hdiff⟩

theorem firstReplyDifference_least (A : Algorithm Ω Qy R O) {f g : Qy → R}
    {ω : Ω} {n : ℕ} (h : A.FirstReplyDifference f g ω n) :
    ∀ i < n, ¬ (A.Active f ω i ∧ g (A.nthQuery f ω i) ≠ f (A.nthQuery f ω i)) := by
  intro i hi hbad
  have hq := (h.2.2.1 i hi.le).2
  have hr := h.2.2.2.1 i hi
  rw [← hq] at hr
  exact hbad.2 hr.symm

theorem reference_discrepancy_le_countOn {d : ℕ} {D δ esc : ℝ}
    [MeasurableSpace C] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure C) [IsProbabilityMeasure ν]
    (S : Set (Input d D δ esc)) (I : C → S) (J : S)
    (hI : Measurable fun p : C × PositiveQuery d => (I p.1).val.positiveOracle p.2)
    {W : C → Set (PositiveQuery d)}
    (hW : MeasurableSet {p : C × PositiveQuery d | p.2 ∈ W p.1})
    (hagree : ∀ c, ∀ q ∉ W c, (I c).val.positiveOracle q = J.val.positiveOracle q)
    {ρ : ℝ≥0∞} (hρ : ∀ q, ν {c | q ∈ W c} ≤ ρ) :
    (ν.prod μ) (A.referenceReplyDiscrepancy J.val.positiveOracle
      (fun c => (I c).val.positiveOracle)) ≤ ρ*positiveCountOn A μ S := by
  exact (A.referenceReplyDiscrepancy_measure_le J.val.measurable_positiveOracle hI hW hagree hρ).trans
    (mul_le_mul' le_rfl (positive_expectedCount_le_countOn A μ S J))

end DiffusionLower.Algorithm
