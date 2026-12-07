import DiffusionLower.Smoothness.Tempered
import DiffusionLower.Dense.Grid

/-!
# The suppression factor in the growth class

Milestone M7.6e.  `Dense.removedNumerator` multiplies each likelihood weight by
`1 - cutoff (w / K)`.  The weight itself is unbounded — it is a ratio of the
Gaussian kernel to the reference density — so a naive chain rule produces
unbounded factors.  What saves the bound is the support of the cutoff: for
`j ≥ 1` the `j`-th derivative of `cutoff` vanishes off `[1,2]`, so the products

  `Ψ₀ r = 1 - cutoff r`,  `Ψⱼ r = -cutoff⁽ʲ⁾(r) rʲ`  (`j ≥ 1`)

are all bounded.  Differentiating `Ψⱼ ∘ ξ` in the noise variance produces
`Ψⱼ₊₁ ∘ ξ` and `Ψⱼ ∘ ξ` again, times the logarithmic derivative of `ξ`, so
`Tempered.of_family` applies and every `t`-derivative of the suppression factor
is bounded.
-/

open Set
open scoped ContDiff Topology

namespace DiffusionLower

/-- The family attached to the cutoff. -/
noncomputable def cutoffPsi : ℕ → ℝ → ℝ
  | 0 => fun r => 1 - Dense.cutoff r
  | (j + 1) => fun r => -(iteratedDeriv (j + 1) Dense.cutoff r * r ^ (j + 1))

theorem cutoffPsi_zero (r : ℝ) : cutoffPsi 0 r = 1 - Dense.cutoff r := rfl

theorem cutoffPsi_succ (j : ℕ) (r : ℝ) :
    cutoffPsi (j + 1) r = -(iteratedDeriv (j + 1) Dense.cutoff r * r ^ (j + 1)) := rfl

/-- Iterated derivatives of the cutoff are smooth. -/
theorem contDiff_iteratedDeriv_cutoff (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j Dense.cutoff) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv j Dense.contDiff_cutoff

/-- Off `[1,2]` the cutoff is locally constant, so its derivatives vanish. -/
theorem iteratedDeriv_cutoff_eq_zero (j : ℕ) {r : ℝ} (hr : r ∉ Icc (1 : ℝ) 2) :
    iteratedDeriv (j + 1) Dense.cutoff r = 0 := by
  rcases lt_or_ge r 1 with hr1 | hr1
  · have heq : Dense.cutoff =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr1] with s hs
      exact Dense.cutoff_of_le_one (le_of_lt hs)
    rw [heq.iteratedDeriv_eq (j + 1)]
    simp
  · have hr2 : (2 : ℝ) < r := by
      by_contra hcon
      exact hr (Set.mem_Icc.2 ⟨hr1, le_of_not_gt hcon⟩)
    have heq : Dense.cutoff =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr2] with s hs
      exact Dense.cutoff_of_two_le (le_of_lt hs)
    rw [heq.iteratedDeriv_eq (j + 1), iteratedDeriv_const]
    simp

/-- Every member of the family is bounded. -/
theorem exists_bound_cutoffPsi (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, ‖cutoffPsi j r‖ ≤ M := by
  match j with
  | 0 =>
      refine ⟨1, zero_le_one, fun r => ?_⟩
      rw [cutoffPsi_zero, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Dense.cutoff_le_one r], by linarith [Dense.cutoff_nonneg r]⟩
  | (i + 1) =>
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
        (contDiff_iteratedDeriv_cutoff (i + 1)).continuous.continuousOn
      refine ⟨max M 0 * 2 ^ (i + 1), by positivity, fun r => ?_⟩
      by_cases hr : r ∈ Icc (1 : ℝ) 2
      · have hrabs : |r| ≤ 2 := by
          rw [abs_le]
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hbd : ‖iteratedDeriv (i + 1) Dense.cutoff r‖ ≤ max M 0 :=
          le_trans (hM r hr) (le_max_left _ _)
        have hpow : |r| ^ (i + 1) ≤ 2 ^ (i + 1) := pow_le_pow_left₀ (abs_nonneg r) hrabs _
        calc ‖cutoffPsi (i + 1) r‖
            = ‖iteratedDeriv (i + 1) Dense.cutoff r‖ * |r| ^ (i + 1) := by
              rw [cutoffPsi_succ, Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, Real.norm_eq_abs]
          _ ≤ max M 0 * 2 ^ (i + 1) :=
              mul_le_mul hbd hpow (by positivity) (le_max_right _ _)
      · rw [cutoffPsi_succ, iteratedDeriv_cutoff_eq_zero i hr, zero_mul, neg_zero, norm_zero]
        positivity

/-- Each member of the family is smooth. -/
theorem contDiff_cutoffPsi (j : ℕ) : ContDiff ℝ ∞ (cutoffPsi j) := by
  match j with
  | 0 => exact contDiff_const.sub Dense.contDiff_cutoff
  | (i + 1) =>
      exact ((contDiff_iteratedDeriv_cutoff (i + 1)).mul (contDiff_id.pow (i + 1))).neg

/-- Differentiating the family: `r Ψⱼ'(r) = Ψⱼ₊₁(r) + j Ψⱼ(r)`. -/
theorem exists_hasDerivAt_cutoffPsi (j : ℕ) (r : ℝ) :
    ∃ d : ℝ, HasDerivAt (cutoffPsi j) d r ∧
      r * d = cutoffPsi (j + 1) r + (j : ℝ) * cutoffPsi j r := by
  have hder : ∀ i : ℕ, HasDerivAt (fun y => iteratedDeriv i Dense.cutoff y)
      (iteratedDeriv (i + 1) Dense.cutoff r) r := fun i =>
    hasDerivAt_iteratedDeriv (s := univ) isOpen_univ Dense.contDiff_cutoff.contDiffOn
      (mem_univ r) i
  match j with
  | 0 =>
      refine ⟨-(iteratedDeriv 1 Dense.cutoff r), ?_, ?_⟩
      · have h0 : HasDerivAt (fun y => Dense.cutoff y) (iteratedDeriv 1 Dense.cutoff r) r := by
          simpa using hder 0
        exact h0.const_sub (1 : ℝ)
      · rw [cutoffPsi_succ, cutoffPsi_zero]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        ring
  | (i + 1) =>
      refine ⟨-(iteratedDeriv (i + 1 + 1) Dense.cutoff r * r ^ (i + 1) +
        iteratedDeriv (i + 1) Dense.cutoff r * (((i + 1 : ℕ) : ℝ) * r ^ i)), ?_, ?_⟩
      · have h1 := hder (i + 1)
        have h2 : HasDerivAt (fun y : ℝ => y ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * r ^ i) r := by
          simpa using hasDerivAt_pow (i + 1) r
        exact (h1.mul h2).neg
      · rw [cutoffPsi_succ, cutoffPsi_succ]
        push_cast
        ring

/-- **Every `t`-derivative of the suppression factor is bounded.** -/
theorem tempered_cutoffPsi {X : Type*} [NormedAddCommGroup X] {ξ g : ℝ → X → ℝ}
    (hsmooth : ∀ x, ContDiffOn ℝ ∞ (fun t => ξ t x) (Ioi 0))
    (hd : ∀ t, 0 < t → ∀ x, deriv (fun s => ξ s x) t = ξ t x * g t x)
    (hg : Tempered (fun _ _ => (1 : ℝ)) g) (j : ℕ) :
    Tempered (fun _ (_ : X) => (1 : ℝ)) (fun t x => cutoffPsi j (ξ t x)) := by
  refine Tempered.of_family (u := fun i t x => cutoffPsi i (ξ t x)) ?_ ?_ ?_ hg j
  · intro i x
    exact (contDiff_cutoffPsi i).comp_contDiffOn (hsmooth x)
  · intro i
    obtain ⟨M, hM, hbd⟩ := exists_bound_cutoffPsi i
    exact ⟨M, hM, fun t _ x => hbd _⟩
  · intro i t ht x
    obtain ⟨d, hderiv, hrel⟩ := exists_hasDerivAt_cutoffPsi i (ξ t x)
    have hξ : HasDerivAt (fun s => ξ s x) (deriv (fun s => ξ s x) t) t :=
      DifferentiableAt.hasDerivAt
        (((hsmooth x).contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp))
    have hchain : HasDerivAt (fun s => cutoffPsi i (ξ s x))
        (d * deriv (fun s => ξ s x) t) t := hderiv.comp t hξ
    rw [hchain.deriv, hd t ht x, ← mul_assoc, mul_comm d (ξ t x), hrel]

end DiffusionLower
