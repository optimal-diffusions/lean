import SqrtDiffusion.November.WindowCharge
import SqrtDiffusion.November.CapOccupation

open MeasureTheory Set Finset

namespace SqrtDiffusion.November

/-- Counting section, eqs. counting-exception-set to step-occupation. The
aligned bisection count, its coarse/boundary reserve, and deterministic-time
persistence are the input interfaces. The exceptional event is constructed
from the exact covariance process alone. -/
theorem step_occupation_of_grid_count {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : ℝ → Ω → ℝ)
    (hF : Measurable (Function.uncurry F)) (K : Ω → ℕ) (stepBad : Set Ω)
    (a b h σ A ε base : ℝ) (J N : ℕ) (starts : ℕ → Finset ℝ)
    (hh : 0 < h) (hσ : 0 < σ) (hA : 0 < A) (hε : 0 ≤ ε)
    (hint : ∀ ω, IntegrableOn (fun t ↦ F t ω) (Icc a b))
    (hpos : ∀ ω t, t ∈ Icc a b → 0 ≤ F t ω)
    (hcard : ∀ j ≤ J, (starts j).card ≤ N)
    (inside : ∀ j ≤ J, ∀ s ∈ starts j, Ioc (s - 2 ^ j * h) s ⊆ Icc a b)
    (disj : ∀ j ≤ J, PairwiseDisjoint (↑(starts j) : Set ℝ) (fun s ↦ Ioc (s - 2 ^ j * h) s))
    (hpersist : ∀ j ≤ J, ∀ s ∈ starts j, ∀ r ∈ Icc (s - 2 ^ j * h) s,
      P.real {ω | σ / (4 * (2 ^ j * h)) < F s ω ∧ F r ω ≤ (4 * σ / A) / (2 ^ j * h)} ≤ ε)
    (hcount : ∀ ω ∉ stepBad, (K ω : ℝ) ≤ base +
      ∑ j ∈ range (J + 1), ∑ s ∈ starts j, (if σ / (4 * (2 ^ j * h)) < F s ω then (1 : ℝ) else 0)) :
    ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ (N * (J + 1) : ℕ) * (2 * ε) ∧
      ∀ ω ∉ stepBad, ω ∉ B → (K ω : ℝ) ≤ base + (A / σ) * occupation a b F ω := by
  classical
  let len := fun j : ℕ ↦ (2 : ℝ) ^ j * h
  let hi := fun j ↦ σ / (4 * len j)
  let lo := fun j ↦ (4 * σ / A) / len j
  let B := fun j ↦ ⋃ s ∈ starts j, badWindow F s (len j) (hi j) (lo j)
  refine ⟨⋃ j ∈ range (J + 1), B j, ?_, ?_, ?_⟩
  · exact Finset.measurableSet_biUnion _ fun j _ ↦ Finset.measurableSet_biUnion _ fun s _ ↦
      measurableSet_badWindow F hF _ _ _ _
  · have each (j : ℕ) (hj : j ∈ range (J + 1)) : P.real (B j) ≤ N * (2 * ε) := by
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      calc
        _ ≤ _ := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _s ∈ starts j, 2 * ε := sum_le_sum fun s hs ↦
          badWindow_mass P F hF s (len j) (hi j) (lo j) ε (by dsimp [len]; positivity) (hpersist j hj' s hs)
        _ = ((starts j).card : ℝ) * (2 * ε) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard j hj') (by positivity)
    calc
      _ ≤ _ := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ range (J + 1), (N : ℝ) * (2 * ε) := sum_le_sum each
      _ = _ := by simp; ring
  · intro ω hs hB
    have good j (hj : j ≤ J) s (hs' : s ∈ starts j) : ω ∉ badWindow F s (len j) (hi j) (lo j) :=
      fun hm ↦ hB (mem_iUnion₂.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), mem_iUnion₂.mpr ⟨s, hs', hm⟩⟩)
    have hcharge := charge_interior_windows F ω a b h (4 * σ / A) J starts hi hh (by positivity)
      (hF.comp measurable_prodMk_right) (hint ω) (hpos ω) inside disj good
    have heq : 4 / (4 * σ / A) = A / σ := by field_simp
    rw [heq] at hcharge
    exact (hcount ω hs).trans (add_le_add le_rfl hcharge)

end SqrtDiffusion.November
