import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Finset

namespace SqrtDiffusion.November

private theorem reciprocal_sum (n : ℕ) (h : ℝ) (hh : 0 < h) :
    ∑ j ∈ range n, 1 / (2 ^ j * h) ≤ 2 / h := by
  induction n generalizing h with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ, mul_assoc, pow_zero, one_mul]
    calc
      _ ≤ 2 / (2 * h) + 1 / h := add_le_add (ih (2 * h) (by positivity)) le_rfl
      _ = _ := by field_simp; ring

/-- Counting section, lines 71–76. A geometric suffix over the qualifying scales. -/
theorem dyadic_charge (J : ℕ) (h c y : ℝ) (hh : 0 < h) (hc : 0 < c) (hy : 0 ≤ y) :
    ∑ j ∈ range (J + 1), (if c / (2 ^ j * h) < y then 1 / (2 ^ j * h) else 0)
      ≤ 2 * y / c := by
  suffices H : ∀ (n : ℕ) (h : ℝ), 0 < h →
      ∑ j ∈ range n, (if c / (2 ^ j * h) < y then 1 / (2 ^ j * h) else 0)
        ≤ 2 * y / c from H _ _ hh
  intro n
  induction n with
  | zero => intro h _; simp only [range_zero, sum_empty]; positivity
  | succ n ih =>
    intro h hh
    by_cases h₀ : c / h < y
    · calc
        _ ≤ ∑ j ∈ range (n + 1), 1 / (2 ^ j * h) := by
          apply sum_le_sum
          intro j _
          split_ifs
          · exact le_rfl
          · positivity
        _ ≤ 2 / h := reciprocal_sum _ _ hh
        _ ≤ _ := by
          have hcy := (div_lt_iff₀ hh).mp h₀
          apply (div_le_div_iff₀ hh hc).mpr
          linarith
    · rw [sum_range_succ']
      simp only [pow_succ, mul_assoc, pow_zero, one_mul]
      simpa only [h₀, ↓reduceIte, add_zero] using ih (2 * h) (by positivity)

end SqrtDiffusion.November
