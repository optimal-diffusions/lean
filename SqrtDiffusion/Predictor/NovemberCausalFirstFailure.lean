import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Data.Nat.Find

/-! The source first-failure sum uses unnormalized path losses on preceding
success events. This does not condition the law on the current failure. -/

open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {Ω : Type*}

/-- The good starting gate, followed by no failure strictly before i. -/
def precedingSuccess (start : Set Ω) (failure : ℕ → Set Ω) (i : ℕ) : Set Ω :=
  {x | x ∈ start ∧ ∀ j < i, x ∉ failure j}

def firstFailureAt (start : Set Ω) (failure : ℕ → Set Ω) (i : ℕ) : Set Ω :=
  precedingSuccess start failure i ∩ failure i

theorem failures_eq_first (start : Set Ω) (failure : ℕ → Set Ω) (N : ℕ) :
    (start ∩ ⋃ i : Fin N, failure i.val) = ⋃ i : Fin N, firstFailureAt start failure i.val := by
  classical
  ext x
  constructor
  · rintro ⟨hstart, hfail⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hfail
    have hex : ∃ n, x ∈ failure n := ⟨i.val,hi⟩
    have hlt : Nat.find hex < N := (Nat.find_min' hex hi).trans_lt i.isLt
    exact Set.mem_iUnion.mpr ⟨⟨Nat.find hex,hlt⟩,
      ⟨⟨hstart,fun _ hj => Nat.find_min hex hj⟩,Nat.find_spec hex⟩⟩
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact ⟨hi.1.1,Set.mem_iUnion.mpr ⟨i,hi.2⟩⟩

variable [MeasurableSpace Ω]

/-- Finite aggregation of first violations. The premises are measures of
joint events, never conditional probabilities renormalized by earlier success. -/
theorem measure_failure_le_of_first
    (μ : Measure Ω) (start : Set Ω) (failure : ℕ → Set Ω)
    (N : ℕ) (budget : Fin N → ℝ≥0∞)
    (hb : ∀ i : Fin N, μ (firstFailureAt start failure i.val) ≤ budget i) :
    μ (start ∩ ⋃ i : Fin N, failure i.val) ≤ ∑ i, budget i := by
  rw [failures_eq_first]
  exact (measure_iUnion_fintype_le μ _).trans
    (Finset.sum_le_sum fun i _ => hb i)

/-- Each Gaussian localization failure and learned-score threshold violation
is charged on the same preceding-success gate. -/
theorem measure_first_failure_two_sources
    (μ : Measure Ω) (start : Set Ω) (localFail scoreFail : ℕ → Set Ω)
    (N : ℕ) (a b : Fin N → ℝ≥0∞)
    (hA : ∀ i : Fin N,
      μ (precedingSuccess start (fun j => localFail j ∪ scoreFail j) i.val
        ∩ localFail i.val) ≤ a i)
    (hB : ∀ i : Fin N,
      μ (precedingSuccess start (fun j => localFail j ∪ scoreFail j) i.val
        ∩ scoreFail i.val) ≤ b i) :
    μ (start ∩ ⋃ i : Fin N, localFail i.val ∪ scoreFail i.val) ≤
      (∑ i, a i) + ∑ i, b i := by
  rw [← Finset.sum_add_distrib]
  apply measure_failure_le_of_first μ start (fun j => localFail j ∪ scoreFail j) N (fun i => a i+b i)
  intro i
  rw [firstFailureAt, Set.inter_union_distrib_left]
  exact (measure_union_le _ _).trans (add_le_add (hA i) (hB i))

end SqrtDiffusion.Predictor.NovemberCausal
