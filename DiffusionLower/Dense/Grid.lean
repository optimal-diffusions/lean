import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# The doubling grid in the dense codebook construction

`main_lower.tex`, `eq:local-prior`, `eq:dense-information-window`, and
`eq:dense-grid-bounds`. Cloud indices are zero based; source cloud `i+1`
has `cloudSize m i` words. The cutoff is the actual smooth cutoff from §2.
-/

open scoped BigOperators ContDiff Topology

namespace DiffusionLower.Dense

/-- The size of zero-based cloud `i`. -/
def cloudSize (m i : ℕ) : ℕ := 2 ^ (m + i + 1)

@[simp] theorem cloudSize_pos (m i : ℕ) : 0 < cloudSize m i := by
  exact pow_pos (by norm_num) _

theorem cloudSize_succ (m i : ℕ) : cloudSize m (i + 1) = 2 * cloudSize m i := by
  simp only [cloudSize, show m + (i + 1) + 1 = (m + i + 1) + 1 by omega, pow_succ]
  omega

theorem sum_cloudSize_add (m N : ℕ) :
    (∑ i ∈ Finset.range N, cloudSize m i) + cloudSize m 0 = cloudSize m N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, cloudSize_succ]
    omega

theorem sum_cloudSize_lt (m : ℕ) :
    (∑ i ∈ Finset.range m, cloudSize m i) < 2 * 4 ^ m := by
  have h := sum_cloudSize_add m m
  have heq : cloudSize m m = 2 * 4 ^ m := by
    rw [cloudSize, show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]
    norm_num
    omega
  rw [heq] at h
  have := cloudSize_pos m 0
  omega

/-- The manuscript's cutoff, with transition from `1` to `2`. -/
noncomputable def cutoff (r : ℝ) : ℝ := Real.smoothTransition (r - 1)

theorem cutoff_nonneg (r : ℝ) : 0 ≤ cutoff r := Real.smoothTransition.nonneg _
theorem cutoff_le_one (r : ℝ) : cutoff r ≤ 1 := Real.smoothTransition.le_one _
theorem cutoff_of_le_one {r : ℝ} (hr : r ≤ 1) : cutoff r = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutoff_of_two_le {r : ℝ} (hr : 2 ≤ r) : cutoff r = 1 := by
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem half_sum_le (N : ℕ) :
    (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i) ≤ 2 := by
  have h := geom_sum_mul_neg (1 / 2 : ℝ) N
  have hp : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  nlinarith

theorem sum_inv_cloudSize_le (m : ℕ) :
    (∑ i ∈ Finset.range m, (cloudSize m i : ℝ)⁻¹) ≤ 1 / (2 : ℝ) ^ m := by
  have heq (i : ℕ) : (cloudSize m i : ℝ)⁻¹ =
      (1 / (2 : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ i := by
    simp only [cloudSize, Nat.cast_pow, Nat.cast_ofNat]
    rw [show m + i + 1 = (m + 1) + i by omega, pow_add, mul_inv_rev]
    simp only [one_div, inv_pow]
    ring
  simp_rw [heq]
  rw [← Finset.mul_sum]
  calc
    _ ≤ 1 / (2 : ℝ) ^ (m + 1) * 2 :=
      mul_le_mul_of_nonneg_left (half_sum_le m) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

/-- The geometric word count appearing inside the visibility expectation. -/
theorem threshold_word_count_le (m N : ℕ) {K y : ℝ} (hK : 0 < K) (hy : 0 ≤ y) :
    (∑ i ∈ Finset.range N,
      if K * (cloudSize m i : ℝ) < y then (cloudSize m i : ℝ) else 0) ≤ 2 * y / K := by
  induction N with
  | zero => simp; positivity
  | succ N ih =>
    rw [Finset.sum_range_succ]
    split_ifs with hN
    · have hsum : (∑ i ∈ Finset.range N,
          if K * (cloudSize m i : ℝ) < y then (cloudSize m i : ℝ) else 0)
          ≤ (cloudSize m N : ℝ) := by
        calc
          _ ≤ ∑ i ∈ Finset.range N, (cloudSize m i : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            split_ifs
            · exact le_rfl
            · positivity
          _ ≤ (cloudSize m N : ℝ) := by
            have h := sum_cloudSize_add m N
            exact_mod_cast (show (∑ i ∈ Finset.range N, cloudSize m i) ≤ cloudSize m N by omega)
      apply (le_div_iff₀ hK).2
      nlinarith
    · simpa using ih

private theorem dyadic_mass_le (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ i ∈ Finset.range N, a / (2 : ℝ) ^ i) ≤ 2 * a := by
  simp_rw [div_eq_mul_inv, ← inv_pow]
  rw [← Finset.mul_sum]
  simpa only [one_div, mul_comm] using mul_le_mul_of_nonneg_left (half_sum_le N) ha

private theorem dyadic_suppression_le (N : ℕ) {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    (∑ i ∈ Finset.range N, (a / (2 : ℝ) ^ i) *
      (1 - cutoff (a / (K * (2 : ℝ) ^ i))) ^ 2) ≤ 4 * K := by
  induction N generalizing a with
  | zero => simp; positivity
  | succ N ih =>
    by_cases haK : a < 2 * K
    · calc
        _ ≤ ∑ i ∈ Finset.range (N + 1), a / (2 : ℝ) ^ i := by
          apply Finset.sum_le_sum
          intro i _
          have h0 := cutoff_nonneg (a / (K * (2 : ℝ) ^ i))
          have h1 := cutoff_le_one (a / (K * (2 : ℝ) ^ i))
          apply mul_le_of_le_one_right (by positivity)
          nlinarith
        _ ≤ 2 * a := dyadic_mass_le _ ha
        _ ≤ 4 * K := by linarith
    · rw [Finset.sum_range_succ']
      have hcut : cutoff (a / K) = 1 := by
        apply cutoff_of_two_le
        exact (le_div_iff₀ hK).2 (by linarith)
      simp only [pow_zero, div_one, mul_one, hcut, sub_self, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero]
      convert ih (a := a / 2) (by positivity) using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      have h1 : a / (2 ^ i * 2) = a / 2 / (2 : ℝ) ^ i := by ring
      have h2 : a / (K * (2 ^ i * 2)) = a / 2 / (K * (2 : ℝ) ^ i) := by ring
      rw [h1, h2]

/-- The first bound of `eq:dense-grid-bounds`, for arbitrary nonnegative likelihood. -/
theorem suppression_sum_le (m : ℕ) {K y : ℝ} (hK : 0 < K) (hy : 0 ≤ y) :
    (∑ i ∈ Finset.range m, y / (cloudSize m i : ℝ) *
      (1 - cutoff (y / (K * (cloudSize m i : ℝ)))) ^ 2) ≤ 4 * K := by
  convert dyadic_suppression_le m (a := y / (2 : ℝ) ^ (m + 1)) (by positivity) hK using 1
  apply Finset.sum_congr rfl
  intro i _
  have hn : (cloudSize m i : ℝ) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ i := by
    simp only [cloudSize, Nat.cast_pow, Nat.cast_ofNat]
    rw [show m + i + 1 = (m + 1) + i by omega, pow_add]
  rw [hn]
  have h1 : y / (2 ^ (m + 1) * 2 ^ i) = y / (2 : ℝ) ^ (m + 1) / 2 ^ i := by ring
  have h2 : y / (K * (2 ^ (m + 1) * 2 ^ i)) = y / (2 : ℝ) ^ (m + 1) / (K * 2 ^ i) := by ring
  rw [h1, h2]

/-- Adjacent clouds have disjoint open cutoff transition intervals. -/
theorem transition_unique (m i j : ℕ) {K y : ℝ} (hK : 0 < K)
    (hi : 1 < y / (K * (cloudSize m i : ℝ)) ∧ y / (K * (cloudSize m i : ℝ)) < 2)
    (hj : 1 < y / (K * (cloudSize m j : ℝ)) ∧ y / (K * (cloudSize m j : ℝ)) < 2) :
    i = j := by
  have hord (a b : ℕ) (hab : a < b) : 2 * (cloudSize m a : ℝ) ≤ (cloudSize m b : ℝ) := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← cloudSize_succ]
    exact_mod_cast (show cloudSize m (a + 1) ≤ cloudSize m b from
      Nat.pow_le_pow_right (by omega) (by omega))
  have hni : (0 : ℝ) < cloudSize m i := by exact_mod_cast cloudSize_pos m i
  have hnj : (0 : ℝ) < cloudSize m j := by exact_mod_cast cloudSize_pos m j
  have hpi : 0 < K * (cloudSize m i : ℝ) := mul_pos hK hni
  have hpj : 0 < K * (cloudSize m j : ℝ) := mul_pos hK hnj
  have hi1 := (lt_div_iff₀ hpi).1 hi.1
  have hi2 := (div_lt_iff₀ hpi).1 hi.2
  have hj1 := (lt_div_iff₀ hpj).1 hj.1
  have hj2 := (div_lt_iff₀ hpj).1 hj.2
  rcases lt_trichotomy i j with hij | hij | hij
  · have := mul_le_mul_of_nonneg_left (hord i j hij) hK.le
    nlinarith
  · exact hij
  · have := mul_le_mul_of_nonneg_left (hord j i hij) hK.le
    nlinarith


/-- Flatness includes both endpoints, which neighboring windows share. -/
theorem deriv_cutoff_of_le_one {r : ℝ} (hr : r ≤ 1) : deriv cutoff r = 0 := by
  apply IsLocalMin.deriv_eq_zero
  apply Filter.Eventually.of_forall
  intro x
  rw [cutoff_of_le_one hr]
  exact cutoff_nonneg x

theorem deriv_cutoff_of_two_le {r : ℝ} (hr : 2 ≤ r) : deriv cutoff r = 0 := by
  apply IsLocalMax.deriv_eq_zero
  apply Filter.Eventually.of_forall
  intro x
  rw [cutoff_of_two_le hr]
  exact cutoff_le_one x

/-- A single absolute cutoff derivative bound. -/
theorem exists_bound_deriv_cutoff :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, |deriv cutoff r| ≤ M := by
  have hc : Continuous (deriv cutoff) := contDiff_cutoff.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun r => ?_⟩
  by_cases hr : r ≤ 1
  · rw [deriv_cutoff_of_le_one hr, abs_zero]
    exact le_max_right _ _
  by_cases hr2 : 2 ≤ r
  · rw [deriv_cutoff_of_two_le hr2, abs_zero]
    exact le_max_right _ _
  have hb : |deriv cutoff r| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM r ⟨by linarith, by linarith⟩
  exact hb.trans (le_max_left _ _)

/-- Total removed fraction, exactly `h` of `eq:dense-information-window`. -/
noncomputable def removedFraction (m : ℕ) (K z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (1 - cutoff (Real.exp z / (K * (cloudSize m i : ℝ))))

theorem hasDerivAt_removedFraction (m : ℕ) (K z : ℝ) :
    HasDerivAt (removedFraction m K)
      (∑ i ∈ Finset.range m, -deriv cutoff (Real.exp z / (K * (cloudSize m i : ℝ))) *
        (Real.exp z / (K * (cloudSize m i : ℝ)))) z := by
  unfold removedFraction
  apply HasDerivAt.fun_sum
  intro i _
  have hd := (contDiff_cutoff.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := Real.exp z / (K * (cloudSize m i : ℝ)))
  convert (hd.comp z ((Real.hasDerivAt_exp z).div_const (K * (cloudSize m i : ℝ)))).const_sub 1 using 1
  · rfl
  · ring

/-- The second bound of `eq:dense-grid-bounds`, uniform in the cloud count and `K`. -/
theorem exists_bound_deriv_removedFraction :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (K : ℝ), 0 < K → ∀ z : ℝ,
      |deriv (removedFraction m K) z| ≤ C := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_cutoff
  refine ⟨2 * M, by positivity, fun m K hK z => ?_⟩
  rw [(hasDerivAt_removedFraction m K z).deriv]
  let r (i : ℕ) : ℝ := Real.exp z / (K * (cloudSize m i : ℝ))
  let d (i : ℕ) : ℝ := -deriv cutoff (r i) * r i
  change |∑ i ∈ Finset.range m, d i| ≤ 2 * M
  have active (i : ℕ) (hi : d i ≠ 0) : 1 < r i ∧ r i < 2 := by
    constructor
    · by_contra h
      have hz := deriv_cutoff_of_le_one (not_lt.mp h)
      exact hi (by simp [d, hz])
    · by_contra h
      have hz := deriv_cutoff_of_two_le (not_lt.mp h)
      exact hi (by simp [d, hz])
  by_cases hex : ∃ i ∈ Finset.range m, d i ≠ 0
  · obtain ⟨i, hi, hdi⟩ := hex
    have hsingle : (∑ j ∈ Finset.range m, d j) = d i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        by_contra hdj
        exact hji (transition_unique m j i hK (active j hdj) (active i hdi))
      · intro hnot
        exact (hnot hi).elim
    rw [hsingle]
    have hr := active i hdi
    have hdM := hM (r i)
    calc
      |d i| = |deriv cutoff (r i)| * r i := by
        dsimp only [d]
        rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ r i)]
      _ ≤ M * 2 := mul_le_mul hdM hr.2.le (by linarith) hM0
      _ = _ := by ring
  · have hz : ∀ i ∈ Finset.range m, d i = 0 := by simpa using hex
    rw [Finset.sum_eq_zero hz, abs_zero]
    positivity

end DiffusionLower.Dense
