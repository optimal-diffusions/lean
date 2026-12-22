import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibrated interval and covering cost in the compact construction

These are the actual parameters of Lemma 5.2 (with a fixed numerical
smallness threshold for β). The construction does not identify d with k:
the second-moment bound uses d and the covering bound uses k.
-/

open Set

namespace DiffusionLower.Revision20261203

private theorem compact_log_radius_le {s : ℝ} (hs : 64 ≤ s) :
    Real.log (4 * Real.sqrt s) ≤ s/4 := by
  have hs0 : 0 < s := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < s/4 by positivity)
  have h4 := Real.log_le_sub_one_of_pos (show 0 < (4 : ℝ) by norm_num)
  rw [Real.log_div hs0.ne' (by norm_num)] at h
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.sqrt_pos.mpr hs0).ne',
    Real.log_sqrt hs0.le]
  linarith

/-- The interval radius, logarithmic span, score bound and scalar covering
budget of Lemma 5.2. The latent second moment is paid by the ambient d
budget even if the covering budget k is much smaller. -/
theorem compact_parameters_calibrated {d δ k β : ℝ}
    (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β)
    (hβmin : Real.exp (-k/8) ≤ β) (hβmax : β ≤ Real.exp (-64)) :
    let s := Real.log (1/β)
    let L := Real.log (d/(δ*β))
    let r := 4*Real.sqrt s
    let R := min (Real.exp (k/4)) (Real.sqrt (d/(δ*β)))
    let J := Real.log (R/r)
    let b := β/J
    1 ≤ r ∧ r < R ∧ 1 ≤ J ∧
      min k L / 8 ≤ J ∧ J ≤ min k L / 2 ∧
      b * J = β ∧ Real.exp (-k) ≤ b ∧
      δ * b * R^2 ≤ d ∧ 1 + Real.log (2+R) ≤ k := by
  let s := Real.log (1/β)
  let L := Real.log (d/(δ*β))
  let r := 4*Real.sqrt s
  let R := min (Real.exp (k/4)) (Real.sqrt (d/(δ*β)))
  let J := Real.log (R/r)
  let b := β/J
  have hSdef : s = -Real.log β := by simp [s, one_div, Real.log_inv]
  have hs64 : 64 ≤ s := by
    have H := Real.log_le_log hβ0 hβmax
    rw [Real.log_exp] at H
    linarith
  have hsk : s ≤ k/8 := by
    have H := Real.log_le_log (Real.exp_pos _) hβmin
    rw [Real.log_exp] at H
    linarith
  have hd0 : 0 < d := by linarith
  have hδβ : 0 < δ*β := mul_pos hδ0 hβ0
  have hL : s ≤ L := by
    have hA : d/(δ*β) = (d/δ)*(1/β) := by field_simp
    have H : 0 ≤ Real.log (d/δ) := Real.log_nonneg
      ((le_div_iff₀ hδ0).2 (by linarith))
    unfold L
    rw [hA, Real.log_mul (by positivity) (by positivity)]
    linarith
  have hr : 1 ≤ r := by
    have hx : (1:ℝ) ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by linarith)
    unfold r
    linarith
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by
    unfold R
    exact lt_min (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hRlog : Real.log R = min (k/4) (L/2) := by
    have hsqrt : Real.log (Real.sqrt (d/(δ*β))) = L/2 :=
      Real.log_sqrt (by positivity)
    unfold R
    rcases le_total (Real.exp (k/4)) (Real.sqrt (d/(δ*β))) with hl | hl
    · have H := Real.log_le_log (Real.exp_pos _) hl
      rw [Real.log_exp, hsqrt] at H
      rw [min_eq_left hl, Real.log_exp, min_eq_left H]
    · have H := Real.log_le_log (Real.sqrt_pos.mpr (by positivity : 0 < d/(δ*β))) hl
      rw [Real.log_exp, hsqrt] at H
      rw [min_eq_right hl, hsqrt, min_eq_right H]
  have hRloglo : s/2 ≤ Real.log R := by
    rw [hRlog]
    exact le_min (by linarith) (by linarith)
  have hrlog : Real.log r ≤ s/4 := compact_log_radius_le hs64
  have hrLog0 : 0 ≤ Real.log r := Real.log_nonneg hr
  have hrR : r < R := (Real.log_lt_log_iff hr0 hR0).1 (by linarith)
  have hJeq : J = Real.log R - Real.log r := Real.log_div hR0.ne' hr0.ne'
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hJlow : min k L / 8 ≤ J := by
    have hmin : min k L / 4 ≤ Real.log R := by
      rw [hRlog]
      exact le_min (by linarith [min_le_left k L]) (by linarith [min_le_right k L])
    linarith
  have hJhigh : J ≤ min k L / 2 := by
    have hJL : J ≤ L/2 := by
      linarith [min_le_right (k/4) (L/2)]
    have hJK : J ≤ k/2 := by
      linarith [min_le_left (k/4) (L/2)]
    rcases min_cases k L with hl | hl
    · rw [hl.1]; exact hJK
    · rw [hl.1]; exact hJL
  have hβJ : b*J=β := div_mul_cancel₀ _ hJ0.ne'
  have hB0 : 0 < b := div_pos hβ0 hJ0
  have hβB : b ≤ β := (div_le_iff₀ hJ0).2 <|
    by simpa using mul_le_mul_of_nonneg_left hJ1 hβ0.le
  have hbMin : Real.exp (-k) ≤ b := by
    apply (Real.log_le_log_iff (Real.exp_pos _) hB0).mp
    have H : Real.log J ≤ J - 1 := Real.log_le_sub_one_of_pos hJ0
    have hJK : J ≤ k/4 := by linarith [min_le_left (k/4) (L/2)]
    rw [Real.log_exp, show Real.log b = Real.log β - Real.log J from
      Real.log_div hβ0.ne' hJ0.ne']
    linarith
  have hR2 : R^2 ≤ d/(δ*β) := by
    have H : R ≤ Real.sqrt (d/(δ*β)) := min_le_right _ _
    calc
      _ ≤ (Real.sqrt (d/(δ*β)))^2 := (sq_le_sq₀ hR0.le (Real.sqrt_nonneg _)).2 H
      _ = _ := Real.sq_sqrt (by positivity)
  have hMoment : δ*b*R^2 ≤ d := calc
    _ ≤ δ*β*R^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβB hδ0.le) (sq_nonneg _)
    _ ≤ _ := by linarith [(le_div_iff₀ hδβ).1 hR2]
  have hCover : 1 + Real.log (2+R) ≤ k := by
    have hR1 : 1 ≤ R := hr.trans hrR.le
    have H : Real.log (2+R) ≤ Real.log (3*R) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hR0.ne'] at H
    have h3 := Real.log_le_sub_one_of_pos (show 0 < (3:ℝ) by norm_num)
    linarith [min_le_left (k/4) (L/2)]
  exact ⟨hr, hrR, hJ1, hJlow, hJhigh, hβJ, hbMin, hMoment, hCover⟩

/-- Explicit covering of the scaled line segment by at most ceiling(R)+1
balls of radius the scaling factor. No compactness extraction obscures
the count. -/
theorem compact_line_cover {E : Type*} [PseudoMetricSpace E] (f : ℝ → E)
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hDist : ∀ x y, dist (f x) (f y) = c * dist x y) :
    let centers := Finset.range (⌈R⌉₊+1)
    (centers.card : ℝ) ≤ R+2 ∧
      ∀ x ∈ Icc (0:ℝ) R, ∃ j ∈ centers, f x ∈ Metric.closedBall (f (j:ℝ)) c := by
  let centers := Finset.range (⌈R⌉₊+1)
  have hcard : (centers.card : ℝ) ≤ R+2 := by
    dsimp [centers]
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hR]
  refine ⟨hcard, ?_⟩
  intro x hx
  let j := ⌊x⌋₊
  have hj : j ∈ centers := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.floor_mono hx.2).trans (Nat.floor_le_ceil R))
  refine ⟨j, hj, ?_⟩
  rw [Metric.mem_closedBall, hDist, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (Nat.floor_le hx.1))]
  have hFar : x - (j:ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one x]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hFar hc

end DiffusionLower.Revision20261203
