import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smoothness of a parametric integral in a real parameter

Milestone M7.6.  `Smoothness/ParametricIntegral.lean` handles a measure carried
by a compact set, where a constant dominates every order.  When the measure is
spread over the whole space the dominating functions must be supplied at every
order, which is what this file takes as its hypothesis.

The caller provides the whole family of `t`-derivatives of the integrand,
`φ 0, φ 1, φ 2, …`, together with a locally integrable dominating function for
each.  Because the family is indexed rather than produced by iterating
`fderiv`, the value space never changes and the induction stays in one
universe.
-/

open MeasureTheory Metric Set
open scoped ContDiff Topology

namespace DiffusionLower

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A dominated derivative family: `φ (k+1)` is the `t`-derivative of `φ k`,
and each order is locally dominated by an integrable function. -/
structure IsDominatedDerivFamily (μ : Measure X) (U : Set ℝ) (φ : ℕ → ℝ → X → F) :
    Prop where
  measurable : ∀ (k : ℕ) (t : ℝ), AEStronglyMeasurable (φ k t) μ
  hasDerivAt : ∀ (k : ℕ) (y : X), ∀ t ∈ U, HasDerivAt (fun s => φ k s y) (φ (k + 1) t y) t
  bound : ∀ (k : ℕ), ∀ t₀ ∈ U, ∃ ε > 0, ball t₀ ε ⊆ U ∧ ∃ g : X → ℝ, Integrable g μ ∧
    ∀ᵐ y ∂μ, ∀ t ∈ ball t₀ ε, ‖φ k t y‖ ≤ g y

namespace IsDominatedDerivFamily

variable {U : Set ℝ} {φ : ℕ → ℝ → X → F} (h : IsDominatedDerivFamily μ U φ)

include h

theorem integrable (k : ℕ) {t : ℝ} (ht : t ∈ U) : Integrable (φ k t) μ := by
  obtain ⟨ε, hε, -, g, hg, hb⟩ := h.bound k t ht
  refine hg.mono' (h.measurable k t) ?_
  filter_upwards [hb] with y hy using hy t (mem_ball_self hε)

/-- Differentiating under the integral sign, at every order. -/
theorem hasDerivAt_integral (k : ℕ) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s => ∫ y, φ k s y ∂μ) (∫ y, φ (k + 1) t y ∂μ) t := by
  obtain ⟨ε, hε, hsub, g, hg, hb⟩ := h.bound (k + 1) t ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := g)
    (F' := φ (k + 1)) (ball_mem_nhds t hε) ?_ (h.integrable k ht)
    (h.measurable (k + 1) t) ?_ hg ?_).2
  · filter_upwards with s using h.measurable k s
  · filter_upwards [hb] with y hy s hs using hy s hs
  · filter_upwards with y s hs using h.hasDerivAt k y s (hsub hs)

/-- **M7.6, the order-indexed step.**  The integral of every member of the
family is `C^∞` in the parameter. -/
theorem contDiffOn_integral (hU : IsOpen U) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun t => ∫ y, φ k t y ∂μ) U := by
  have key : ∀ (n k : ℕ), ContDiffOn ℝ n (fun t => ∫ y, φ k t y ∂μ) U := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [Nat.cast_zero, contDiffOn_zero]
      intro t₀ ht₀
      refine ContinuousAt.continuousWithinAt ?_
      obtain ⟨ε, hε, -, g, hg, hb⟩ := h.bound k t₀ ht₀
      refine continuousAt_of_dominated ?_ ?_ hg ?_
      · filter_upwards with t using h.measurable k t
      · filter_upwards [ball_mem_nhds t₀ hε] with t ht
        filter_upwards [hb] with y hy using hy t ht
      · filter_upwards with y using (h.hasDerivAt k y t₀ ht₀).continuousAt
    | succ n ih =>
      intro k
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; ring,
        contDiffOn_succ_iff_deriv_of_isOpen hU]
      refine ⟨fun t ht => (h.hasDerivAt_integral k ht).differentiableAt.differentiableWithinAt,
        fun hw => absurd hw (by simp), ?_⟩
      exact (ih (k + 1)).congr fun t ht => (h.hasDerivAt_integral k ht).deriv
  exact contDiffOn_infty.2 fun n => key n k

end IsDominatedDerivFamily

end DiffusionLower
