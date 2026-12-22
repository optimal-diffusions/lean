import DiffusionLower.CurrentManuscript.WindowCalibration
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

/-! Count the literal log-two-spaced candidate sizes in the critical window. -/

open scoped BigOperators

namespace DiffusionLower.CurrentManuscript

theorem dyadic_window_card (s : Finset ℕ) (I w : ℝ) (hw : 0 ≤ w)
    (hwin : ∀ j ∈ s, |j * Real.log 2 - I| ≤ w) :
    (s.card : ℝ) ≤ 1 + 2 * w / Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := s.min'_mem hs
    have hb : b ∈ s := s.max'_mem hs
    have hab : a ≤ b := s.min'_le b hb
    have hsub : s ⊆ Finset.Icc a b := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨s.min'_le j hj, s.le_max' j hj⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcardR : (s.card : ℝ) ≤ (b + 1 - a : ℕ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcardR
    have ha' := (abs_le.mp (hwin a ha)).1
    have hb' := (abs_le.mp (hwin b hb)).2
    have hdist : (b : ℝ) - a ≤ 2 * w / Real.log 2 := by
      apply (le_div_iff₀ hlog).2
      nlinarith
    linarith
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [he, Finset.card_empty, Nat.cast_zero]
    positivity

open MeasureTheory
open SquareRoot.Revised Cloud.Revised

/-- The complete actual probability sum, combining all inside and outside
sizes. This applies to the literal candidates `2^j`, including the size one. -/
theorem actual_dyadic_probability_sum {d : ℕ} (hd : 1 ≤ d) (N : ℕ)
    {t esc : ℝ} (ht : 0 < t) (he : 0 < esc) (he1 : esc ≤ 1) (x : Euc d) :
    (∑ j ∈ Finset.range N, dyadicReplyProbability d esc t x j) ≤
      (1 + 2 / Real.log 2) * currentWindowWidth d esc := by
  classical
  let w := currentWindowWidth d esc
  let I := ∫ y, information d t x y ∂posterior d t x
  let inside := (Finset.range N).filter (fun j : ℕ => |j * Real.log 2 - I| ≤ w)
  let outside := (Finset.range N).filter (fun j : ℕ => ¬|j * Real.log 2 - I| ≤ w)
  have hres := current_window_reserves hd he he1
  have hcard : (inside.card : ℝ) ≤ 1 + 2 * w / Real.log 2 :=
    dyadic_window_card inside I w hres.2.1.le (fun j hj => (Finset.mem_filter.mp hj).2)
  have hinside : (∑ j ∈ inside, dyadicReplyProbability d esc t x j) ≤ inside.card := by
    calc
      _ ≤ ∑ _j ∈ inside, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        let := isProbabilityMeasure_cloudLaw (N := 2 ^ j) hd
        exact measureReal_le_one
      _ = _ := by simp
  have houtside : (∑ j ∈ outside, dyadicReplyProbability d esc t x j) ≤ 33 * Real.sqrt d :=
    calibrated_actual_off_window_sum hd ht he he1 x outside (Finset.filter_subset _ _)
      (fun j hj => lt_of_not_ge (Finset.mem_filter.mp hj).2)
  have hsplit : (∑ j ∈ Finset.range N, dyadicReplyProbability d esc t x j) =
      (∑ j ∈ inside, dyadicReplyProbability d esc t x j) +
        ∑ j ∈ outside, dyadicReplyProbability d esc t x j := by
    dsimp only [inside, outside]
    rw [Finset.sum_filter_add_sum_filter_not]
  have hL := hres.1
  have hS : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) * currentScoreLog esc) :=
    Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hspend : 1 + 33 * Real.sqrt d ≤ w := by
    dsimp only [w, currentWindowWidth]
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  rw [hsplit]
  calc
    _ ≤ (inside.card : ℝ) + 33 * Real.sqrt d := add_le_add hinside houtside
    _ ≤ (1 + 2 * w / Real.log 2) + 33 * Real.sqrt d := by linarith
    _ ≤ w + 2 * w / Real.log 2 := by linarith
    _ = _ := by ring

end DiffusionLower.CurrentManuscript
