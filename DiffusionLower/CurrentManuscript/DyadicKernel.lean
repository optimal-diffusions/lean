import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Summing the critical-window kernel over dyadic sizes

This is the finite geometric-series step in Appendix O of `main_github.tex`.
The offset is arbitrary, so it also covers `log (xi * M_j)`. No asymptotic
constant depends on the number of sizes, the offset, or the observation.
-/

open scoped BigOperators

namespace DiffusionLower.CurrentManuscript

private theorem exp_sub_log_two (x : ℝ) :
    Real.exp (x - Real.log 2) = Real.exp x / 2 := by
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem exponential_ray_sum (N : ℕ) (b z : ℝ) :
    (∑ j ∈ Finset.range N, Real.exp (z - (b + j * Real.log 2))) ≤
      2 * Real.exp (z - b) := by
  induction N generalizing b with
  | zero => simp; positivity
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have he (j : ℕ) : z - (b + (↑(j + 1) : ℝ) * Real.log 2) =
        z - (b + Real.log 2 + j * Real.log 2) := by push_cast; ring
    simp_rw [he]
    have h := ih (b + Real.log 2)
    have hs : z - (b + Real.log 2) = (z - b) - Real.log 2 := by ring
    rw [hs, exp_sub_log_two] at h
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith


/-- The right ray of any finite dyadic lattice has geometric mass at most
`2 exp(-R)` beyond distance `R`. -/
theorem dyadic_right_ray (N : ℕ) (b z R : ℝ) :
    (∑ j ∈ Finset.range N,
      if z + R ≤ b + j * Real.log 2 then Real.exp (z - (b + j * Real.log 2)) else 0) ≤
      2 * Real.exp (-R) := by
  classical
  induction N generalizing b with
  | zero => simp; positivity
  | succ N ih =>
    by_cases hb : z + R ≤ b
    · calc
        _ ≤ ∑ j ∈ Finset.range (N + 1), Real.exp (z - (b + j * Real.log 2)) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs
          · exact le_rfl
          · positivity
        _ ≤ 2 * Real.exp (z - b) := exponential_ray_sum _ _ _
        _ ≤ 2 * Real.exp (-R) := by gcongr; linarith
    · rw [Finset.sum_range_succ']
      have he (j : ℕ) : b + (↑(j + 1) : ℝ) * Real.log 2 =
          b + Real.log 2 + j * Real.log 2 := by push_cast; ring
      simp_rw [he]
      simpa only [Nat.cast_zero, zero_mul, add_zero, ite_eq_right (by exact hb), add_zero] using
        ih (b + Real.log 2)

/-- The reflected left ray obeys the same bound. -/
theorem dyadic_left_ray (N : ℕ) (b z R : ℝ) :
    (∑ j ∈ Finset.range N,
      if b + j * Real.log 2 ≤ z - R then Real.exp (b + j * Real.log 2 - z) else 0) ≤
      2 * Real.exp (-R) := by
  classical
  have h := dyadic_right_ray N (-b - (N - 1 : ℕ) * Real.log 2) (-z) R
  rw [← Finset.sum_range_reflect] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j < N := Finset.mem_range.mp hj
  have hc : (↑(N - 1 - j) : ℝ) = (↑(N - 1) : ℝ) - j := by
    rw [Nat.cast_sub (by omega)]
  rw [hc]
  have he : -b - (↑(N - 1) : ℝ) * Real.log 2 +
      ((↑(N - 1) : ℝ) - j) * Real.log 2 = -(b + j * Real.log 2) := by ring
  rw [he]
  have hi : (-z + R ≤ -(b + j * Real.log 2)) ↔ b + j * Real.log 2 ≤ z - R := by
    constructor <;> intro hh <;> linarith
  have heq : -z - -(b + j * Real.log 2) = b + j * Real.log 2 - z := by ring
  simp only [hi, heq]

/-- Exponential tails summed over an arbitrary finite dyadic lattice.
This bound is uniform in the number of candidate codebook sizes. -/
theorem dyadic_kernel_tail (N : ℕ) (b z R : ℝ) (_hR : 0 ≤ R) :
    (∑ j ∈ Finset.range N,
      if R ≤ |z - (b + j * Real.log 2)| then
        Real.exp (-|z - (b + j * Real.log 2)|) else 0) ≤ 4 * Real.exp (-R) := by
  classical
  calc
    _ ≤ (∑ j ∈ Finset.range N,
        if z + R ≤ b + j * Real.log 2 then Real.exp (z - (b + j * Real.log 2)) else 0) +
      (∑ j ∈ Finset.range N,
        if b + j * Real.log 2 ≤ z - R then Real.exp (b + j * Real.log 2 - z) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases hd : R ≤ |z - (b + j * Real.log 2)|
      · rw [ite_eq_left hd]
        by_cases h : z ≤ b + j * Real.log 2
        · have hr : z + R ≤ b + j * Real.log 2 := by
            rw [abs_of_nonpos (by linarith)] at hd
            linarith
          rw [ite_eq_left hr, abs_of_nonpos (by linarith), neg_neg]
          exact le_add_of_nonneg_right (by positivity)
        · have hl : b + j * Real.log 2 ≤ z - R := by
            rw [abs_of_nonneg (by linarith)] at hd
            linarith
          rw [ite_eq_left hl, abs_of_nonneg (by linarith)]
          have he : -(z - (b + j * Real.log 2)) = b + j * Real.log 2 - z := by ring
          rw [he]
          exact le_add_of_nonneg_left (by positivity)
      · rw [ite_eq_right hd]
        positivity

    _ ≤ 4 * Real.exp (-R) := by
      have hr := dyadic_right_ray N b z R
      have hl := dyadic_left_ray N b z R
      linarith

/-- Any subcollection beyond distance `R` obeys the same bound. -/
theorem dyadic_kernel_subsum {N : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range N)
    (b z R : ℝ) (hR : 0 ≤ R)
    (hd : ∀ j ∈ s, R ≤ |z - (b + j * Real.log 2)|) :
    (∑ j ∈ s, Real.exp (-|z - (b + j * Real.log 2)|)) ≤ 4 * Real.exp (-R) := by
  classical
  calc
    _ = ∑ j ∈ s, if R ≤ |z - (b + j * Real.log 2)| then
        Real.exp (-|z - (b + j * Real.log 2)|) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [ite_eq_left (hd j hj)]
    _ ≤ ∑ j ∈ Finset.range N, if R ≤ |z - (b + j * Real.log 2)| then
        Real.exp (-|z - (b + j * Real.log 2)|) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro j _ _
      positivity
    _ ≤ _ := dyadic_kernel_tail N b z R hR

/-- The global bound for every subcollection of candidate sizes. -/
theorem dyadic_kernel_subsum_le_four {N : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.range N) (b z : ℝ) :
    (∑ j ∈ s, Real.exp (-|z - (b + j * Real.log 2)|)) ≤ 4 := by
  simpa using dyadic_kernel_subsum s hs b z 0 le_rfl (fun j _ => abs_nonneg _)

/-- Away from the critical window, the summed kernel is exponentially small
when the information density lies within its central half-window. -/
theorem dyadic_kernel_outside_window {N : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.range N) (b z I w : ℝ) (hw : 0 ≤ w)
    (hout : ∀ j ∈ s, 3 * w / 4 < |b + j * Real.log 2 - I|)
    (hz : |z - I| ≤ w / 2) :
    (∑ j ∈ s, Real.exp (-|z - (b + j * Real.log 2)|)) ≤
      4 * Real.exp (-w / 4) := by
  have hd (j : ℕ) (hj : j ∈ s) : w / 4 ≤ |z - (b + j * Real.log 2)| := by
    have htri := abs_sub_le (b + j * Real.log 2) z I
    rw [abs_sub_comm (b + j * Real.log 2) z] at htri
    have h := hout j hj
    linarith
  simpa only [neg_div] using dyadic_kernel_subsum s hs b z (w / 4) (by positivity) hd

/-- The kernel localization inequality used before integrating over the
posterior information density. The indicator is the actual tail event. -/
theorem dyadic_kernel_localization {N : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.range N) (b z I w : ℝ) (hw : 0 ≤ w)
    (hout : ∀ j ∈ s, 3 * w / 4 < |b + j * Real.log 2 - I|) :
    (∑ j ∈ s, Real.exp (-|z - (b + j * Real.log 2)|)) ≤
      4 * (if w / 2 < |z - I| then 1 else 0) + 4 * Real.exp (-w / 4) := by
  classical
  by_cases hz : w / 2 < |z - I|
  · simp only [ite_eq_left hz, mul_one]
    exact (dyadic_kernel_subsum_le_four s hs b z).trans
      (le_add_of_nonneg_right (by positivity))
  · simp only [ite_eq_right hz, mul_zero, zero_add]
    exact dyadic_kernel_outside_window s hs b z I w hw hout (le_of_not_gt hz)

/-- The manuscript uses unshifted sizes to define its outside-window set,
then shifts by `log xi` to truncate the likelihood. The shift reserve `w/4`
gives exactly the preceding kernel estimate. -/
theorem dyadic_shifted_kernel_localization {N : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.range N) (b z I w : ℝ) (hw : 0 ≤ w)
    (hb : |b| ≤ w / 4)
    (hout : ∀ j ∈ s, w < |j * Real.log 2 - I|) :
    (∑ j ∈ s, Real.exp (-|z - (b + j * Real.log 2)|)) ≤
      4 * (if w / 2 < |z - I| then 1 else 0) + 4 * Real.exp (-w / 4) := by
  apply dyadic_kernel_localization s hs b z I w hw
  intro j hj
  have htri := abs_sub_le (j * Real.log 2) (b + j * Real.log 2) I
  have he : j * Real.log 2 - (b + j * Real.log 2) = -b := by ring
  rw [he, abs_neg] at htri
  have h := hout j hj
  linarith

end DiffusionLower.CurrentManuscript
