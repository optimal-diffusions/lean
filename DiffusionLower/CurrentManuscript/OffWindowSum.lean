import DiffusionLower.CurrentManuscript.OracleProbability
import DiffusionLower.CurrentManuscript.PosteriorKernel

/-! Sum the actual current oracle disagreement probabilities over dyadic
codebook sizes before estimating the posterior integrals (Appendix O).
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised Cloud.Revised

def dyadicReplyProbability (m : ℕ) (esc t : ℝ) (x : Euc m) (j : ℕ) : ℝ :=
  (cloudLaw m (2 ^ j)).real {S | pointwiseOracle S esc t x ≠ referenceField m t x}

theorem actual_off_window_sum {m N : ℕ} (hm : 1 ≤ m) {t esc ξ w : ℝ}
    (ht : 0 < t) (he : 0 < esc) (hξ : 0 < ξ) (hw : 0 < w) (x : Euc m)
    (s : Finset ℕ) (hs : s ⊆ Finset.range N) (hshift : |Real.log ξ| ≤ w / 4)
    (hout : ∀ j ∈ s, w < |j * Real.log 2 -
      ∫ y, information m t x y ∂posterior m t x|)
    (hsmall : 2 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (m : ℝ)) (w / 2)) ≤ esc ^ 2 / 8) :
    (∑ j ∈ s, dyadicReplyProbability m esc t x j) ≤
      (1 / ξ) * (8 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (m : ℝ)) (w / 2)) +
        4 * Real.exp (-w / 4)) +
      (8 * ξ / esc ^ 2) *
        (4 * Real.sqrt ((m : ℝ) ^ 2 + 4 * m) *
          Real.sqrt (2 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (m : ℝ)) (w / 2))) +
          4 * Real.exp (-w / 4) * m) := by
  let I := ∫ y, information m t x y ∂posterior m t x
  let K := fun j y => Real.exp (-|information m t x y - (Real.log ξ + j * Real.log 2)|)
  have hEach (j : ℕ) (hj : j ∈ s) : dyadicReplyProbability m esc t x j ≤
      (1 / ξ) * (∫ y, K j y ∂posterior m t x) +
      (8 * ξ / esc ^ 2) * ∫ y, K j y * ‖normalizedPosteriorFluctuation m t x y‖ ^ 2
        ∂posterior m t x := by
    have hn : 0 < (2 : ℕ) ^ j := by positivity
    have hnR : 0 < ((2 : ℕ) ^ j : ℝ) := by positivity
    let A : ℝ := ξ * ((2 : ℕ) ^ j : ℝ)
    have hA : 0 < A := mul_pos hξ hnR
    have hlog : Real.log A = Real.log ξ + j * Real.log 2 := by
      dsimp only [A]
      rw [Real.log_mul hξ.ne' hnR.ne', Nat.cast_ofNat, Real.log_pow]
    have hcut : w / 2 < |Real.log A - I| := by
      rw [hlog]
      have htri := abs_sub_le (j * Real.log 2) (Real.log ξ + j * Real.log 2) I
      have heq : j * Real.log 2 - (Real.log ξ + j * Real.log 2) = -Real.log ξ := by ring
      rw [heq, abs_neg] at htri
      have hh := hout j hj
      change w < |j * Real.log 2 - I| at hh
      linarith
    have hp := pointwiseOracle_probability_kernel_off_window hm hn ht he hA
      (by positivity : 0 < w / 2) x hcut hsmall
    have hc1 : (((2 : ℕ) ^ j : ℝ) / A) = 1 / ξ := by
      dsimp only [A]
      field_simp
    have hc2 : 8 * A / (((2 : ℕ) ^ j : ℝ) * esc ^ 2) = 8 * ξ / esc ^ 2 := by
      dsimp only [A]
      field_simp
    norm_num only [Nat.cast_ofNat] at hc1 hc2
    push_cast at hp
    rw [hc1, hc2, hlog] at hp
    simpa only [dyadicReplyProbability, K] using hp
  have hsum := Finset.sum_le_sum hEach
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  apply hsum.trans
  have hU := posterior_dyadic_kernel_sum hm ht x s hs (Real.log ξ) w hw hshift hout
  have hV := posterior_weighted_dyadic_kernel_sum hm ht x s hs (Real.log ξ) w hw hshift hout
  exact add_le_add (mul_le_mul_of_nonneg_left hU (by positivity))
    (mul_le_mul_of_nonneg_left hV (by positivity))

end DiffusionLower.CurrentManuscript
