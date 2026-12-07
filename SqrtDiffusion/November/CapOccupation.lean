import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set

namespace SqrtDiffusion.November

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The time integral on the deterministic closed interval in the counting section. -/
noncomputable def occupation (a b : ℝ) (F : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ u in Icc a b, F u ω

/-- The strict intermediate bound (eq:cap-tail-interface) also composes with a
tail bound whose success event includes equality at the occupation threshold. -/
theorem cap_tail_interface (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℕ) (M : ℕ) (stepBad gridBad : Set Ω) (a b : ℝ) (F : ℝ → Ω → ℝ)
    {C L hc J σ threshold : ℝ} (hcσ : 0 ≤ C / σ)
    (hstep : ∀ ω ∉ stepBad, ω ∉ gridBad →
      (K ω : ℝ) ≤ C * (1 + L / hc + J) + C / σ * occupation a b F ω)
    (hcap : C * (1 + L / hc + J) + C / σ * threshold ≤ M) :
    P.real {ω | M < K ω} ≤ P.real stepBad + P.real gridBad +
      P.real {ω | threshold < occupation a b F ω} := by
  let tail := {ω | threshold < occupation a b F ω}
  have sub : {ω | M < K ω} ⊆ (stepBad ∪ gridBad) ∪ tail := by
    intro ω hω
    by_cases hs : ω ∈ stepBad
    · exact Or.inl (Or.inl hs)
    by_cases hg : ω ∈ gridBad
    · exact Or.inl (Or.inr hg)
    apply Or.inr
    by_contra! h
    have hle : occupation a b F ω ≤ threshold := le_of_not_gt h
    have hKM : (K ω : ℝ) ≤ M := (hstep ω hs hg).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hcσ)).trans hcap)
    exact (Nat.not_lt_of_ge (Nat.cast_le.mp hKM)) hω
  exact (measureReal_mono sub).trans <| (measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl)

/-- Proposition cap-occupation, given its separately stated pathwise count
and the two exceptional-event budgets (eqs. grid-exception-budget and stepsize-error-sum). -/
theorem cap_occupation (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℕ) (M : ℕ) (stepBad gridBad : Set Ω) (a b : ℝ) (F : ℝ → Ω → ℝ)
    {C L hc J σ threshold εexc εnum : ℝ} (hcσ : 0 ≤ C / σ)
    (hstep : ∀ ω ∉ stepBad, ω ∉ gridBad →
      (K ω : ℝ) ≤ C * (1 + L / hc + J) + C / σ * occupation a b F ω)
    (hcap : C * (1 + L / hc + J) + C / σ * threshold ≤ M)
    (hs : P.real stepBad ≤ εexc / 2) (hg : P.real gridBad ≤ εnum / 2) (he : εnum ≤ εexc) :
    P.real {ω | M < K ω} ≤ εexc + P.real {ω | threshold ≤ occupation a b F ω} := by
  have h := cap_tail_interface P K M stepBad gridBad a b F hcσ hstep hcap
  have hi : P.real {ω | threshold < occupation a b F ω} ≤
      P.real {ω | threshold ≤ occupation a b F ω} :=
    measureReal_mono (fun ω (hx : threshold < occupation a b F ω) ↦ hx.le)
  linarith

end SqrtDiffusion.November
