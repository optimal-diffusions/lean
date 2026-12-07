import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.Linarith

/-!
# Tolerant test decisions

The actual acceptance rule and its false-decision event from
`eq:acceptance-rule` and `sec:acceptance-rule`. The gap permits either
answer. These lemmas turn an explicitly proved statistic error estimate into
soundness and completeness; they do not supply any Gaussian or score error
estimate for the implemented tests.
-/

open MeasureTheory Set

namespace SqrtDiffusion.Tests

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Acceptance at the prescribed critical value. -/
def acceptance (computed : Ω → ℝ) (κ ℓ : ℝ) : Set Ω :=
  {ω | computed ω ≤ κ * ℓ}

/-- Either kind of incorrect tolerant decision. -/
def falseDecision (computed tested : Ω → ℝ) (κ ℓ c C : ℝ) : Set Ω :=
  {ω | (computed ω ≤ κ * ℓ ∧ C * ℓ < tested ω) ∨
    (κ * ℓ < computed ω ∧ tested ω ≤ c * ℓ)}

/-- Strict failure of the additive statistic error allowance. -/
def statisticError (computed tested : Ω → ℝ) (ε : ℝ) : Set Ω :=
  {ω | ε < |computed ω - tested ω|}

theorem measurableSet_acceptance {computed : Ω → ℝ} (h : Measurable computed)
    (κ ℓ : ℝ) : MeasurableSet (acceptance computed κ ℓ) :=
  measurableSet_le h measurable_const

theorem measurableSet_falseDecision {computed tested : Ω → ℝ}
    (hc : Measurable computed) (ht : Measurable tested) (κ ℓ c C : ℝ) :
    MeasurableSet (falseDecision computed tested κ ℓ c C) :=
  ((measurableSet_le hc measurable_const).inter
    (measurableSet_lt measurable_const ht)).union
    ((measurableSet_lt measurable_const hc).inter
      (measurableSet_le ht measurable_const))

theorem measurableSet_statisticError {computed tested : Ω → ℝ}
    (hc : Measurable computed) (ht : Measurable tested) (ε : ℝ) :
    MeasurableSet (statisticError computed tested ε) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp (hc.sub ht))

/-- Both margins are explicit. No sign assumptions are needed for this algebraic lemma. -/
theorem soundness_completeness_of_error (computed tested κ ℓ c C ε : ℝ)
    (he : |computed - tested| ≤ ε)
    (hs : κ * ℓ + ε ≤ C * ℓ) (hc : c * ℓ + ε ≤ κ * ℓ) :
    (computed ≤ κ * ℓ → tested ≤ C * ℓ) ∧
      (tested ≤ c * ℓ → computed ≤ κ * ℓ) := by
  have he' := abs_le.mp he
  constructor <;> intro h <;> linarith

omit [MeasurableSpace Ω] in
/-- Every decision is permitted in the tolerant gap. -/
theorem not_falseDecision_of_gap (computed tested : Ω → ℝ) (κ ℓ c C : ℝ)
    (ω : Ω) (hl : c * ℓ < tested ω) (hu : tested ω ≤ C * ℓ) :
    ω ∉ falseDecision computed tested κ ℓ c C := by
  intro h
  rcases h with h | h
  · exact (not_lt_of_ge hu) h.2
  · exact (not_le_of_gt hl) h.2

omit [MeasurableSpace Ω] in
/-- Error control excludes both false decisions, including equality at the critical value. -/
theorem falseDecision_subset_statisticError (computed tested : Ω → ℝ)
    (κ ℓ c C ε : ℝ) (hs : κ * ℓ + ε ≤ C * ℓ)
    (hc : c * ℓ + ε ≤ κ * ℓ) :
    falseDecision computed tested κ ℓ c C ⊆ statisticError computed tested ε := by
  intro ω h
  by_contra hn
  have he : |computed ω - tested ω| ≤ ε := le_of_not_gt hn
  have hh := soundness_completeness_of_error (computed ω) (tested ω) κ ℓ c C ε he hs hc
  rcases h with h | h
  · exact (not_lt_of_ge (hh.1 h.1)) h.2
  · exact (not_lt_of_ge (hh.2 h.2)) h.1

/-- A probability reduction, with the actual statistic-error estimate still to be proved. -/
theorem measure_falseDecision_le_statisticError (μ : Measure Ω)
    (computed tested : Ω → ℝ) (κ ℓ c C ε : ℝ)
    (hs : κ * ℓ + ε ≤ C * ℓ) (hc : c * ℓ + ε ≤ κ * ℓ) :
    μ (falseDecision computed tested κ ℓ c C) ≤ μ (statisticError computed tested ε) :=
  measure_mono (falseDecision_subset_statisticError computed tested κ ℓ c C ε hs hc)

end SqrtDiffusion.Tests
