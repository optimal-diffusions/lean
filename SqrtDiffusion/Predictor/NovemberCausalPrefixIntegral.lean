import SqrtDiffusion.Predictor.NovemberCausalStability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
Integral form of the November causal-stability lemma.
The velocity difference and its integral representation refer to a single
already-computed prefix. A.e. hypotheses deliberately allow junction points
of the piecewise predictor. This result does not assert the stochastic
oracle-transfer hypotheses or the validity of the integral representation
for a specific glued path.
-/

noncomputable section
open MeasureTheory Set

namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-region integral inequality is sufficient for a genuine uniform
bound, using the least upper bound of all actual position errors in the prefix. -/
theorem uniform_prefix_from_velocity
    (gap velocityGap : ℝ → E)
    {t H tStart L C A ν err : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) (hstart : 0 ≤ tStart)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hA : 0 ≤ A) (hν : 0 ≤ ν)
    (hshort : C * L * H ≤ 1 / 2)
    (hErr : IsLUB ((fun x => ‖gap x‖) '' Icc 0 t) err)
    (hrep : ∀ x ∈ Icc 0 t, gap x = ∫ u in 0..x, velocityGap u)
    (hint₀ : ∀ x ∈ Icc 0 t, IntervalIntegrable velocityGap volume 0 (min x tStart))
    (hint₁ : ∀ x ∈ Icc 0 t, IntervalIntegrable velocityGap volume (min x tStart) x)
    (h₀ : ∀ᵐ u : ℝ, u ∈ Ioc 0 (min t tStart) → ‖velocityGap u‖ ≤ C * A)
    (h₁ : ∀ᵐ u : ℝ, u ∈ Ioc tStart t → ‖velocityGap u‖ ≤ C * L * err + C * ν) :
    err ≤ 2 * C * (min t tStart * A + t * ν) := by
  have herr : 0 ≤ err :=
    (norm_nonneg (gap 0)).trans (hErr.1 ⟨0, ⟨le_rfl, ht0⟩, rfl⟩)
  have hlater : 0 ≤ C * L * err + C * ν := by positivity
  apply absorb_prefix_error htH hL hC herr hshort
  apply hErr.2
  rintro _ ⟨x, hx, rfl⟩
  let s := min x tStart
  have hs0 : 0 ≤ s := le_min hx.1 hstart
  have hsx : s ≤ x := min_le_left _ _
  have hsst : s ≤ tStart := min_le_right _ _
  have hfirst : ‖∫ u in 0..s, velocityGap u‖ ≤ (C * A) * s := by
    have h : ∀ᵐ u : ℝ, u ∈ Set.uIoc 0 s → ‖velocityGap u‖ ≤ C * A := by
      filter_upwards [h₀] with u hu hmem
      rw [uIoc_of_le hs0] at hmem
      exact hu ⟨hmem.1, hmem.2.trans (le_min (hsx.trans hx.2) hsst)⟩
    simpa [abs_of_nonneg hs0] using intervalIntegral.norm_integral_le_of_norm_le_const_ae h
  have hsecond : ‖∫ u in s..x, velocityGap u‖ ≤ (C * L * err + C * ν) * (x-s) := by
    have h : ∀ᵐ u : ℝ, u ∈ Set.uIoc s x →
        ‖velocityGap u‖ ≤ C * L * err + C * ν := by
      filter_upwards [h₁] with u hu hmem
      rw [uIoc_of_le hsx] at hmem
      by_cases hst : tStart ≤ x
      · have hse : s = tStart := min_eq_right hst
        exact hu ⟨hse ▸ hmem.1, hmem.2.trans hx.2⟩
      · have hse : s = x := min_eq_left (le_of_not_ge hst)
        exact ((hse ▸ hmem.1).not_ge hmem.2).elim
    simpa [abs_of_nonneg (sub_nonneg.mpr hsx)] using
      intervalIntegral.norm_integral_le_of_norm_le_const_ae h
  have hsmin : s ≤ min t tStart := min_le_min hx.2 le_rfl
  have hbound₀ := mul_le_mul_of_nonneg_left hsmin (mul_nonneg hC hA)
  have hxt : x-s ≤ t := by linarith [hx.2]
  have hbound₁ := mul_le_mul_of_nonneg_left hxt hlater
  change ‖gap x‖ ≤ _
  rw [hrep x hx, ← intervalIntegral.integral_add_adjacent_intervals (hint₀ x hx) (hint₁ x hx)]
  calc
    _ ≤ ‖∫ u in 0..s, velocityGap u‖ + ‖∫ u in s..x, velocityGap u‖ := norm_add_le _ _
    _ ≤ (C * A) * s + (C * L * err + C * ν) * (x-s) := add_le_add hfirst hsecond
    _ ≤ (C * A) * min t tStart + (C * L * err + C * ν) * t := add_le_add hbound₀ hbound₁
    _ = _ := by ring

end SqrtDiffusion.Predictor.NovemberCausal
