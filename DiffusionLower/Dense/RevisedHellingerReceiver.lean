import DiffusionLower.Dense.RevisedCalibration
import DiffusionLower.Model.PositiveQueries
import DiffusionLower.Reduction.ReferenceKL
import DiffusionLower.Reduction.ConditionalHellinger

/-!
# Revised Section 4: rare recognition mass forces paid queries

The source construction supplies an admissible hidden and reference family
and the event/visibility bounds. The generic adaptive transfer below works
for the literal positive-time queries, unrestricted even below delta, and
for all seed laws and eligible input subtypes. It uses no KL premise.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.Dense.RevisedCalibration

variable {d : ℕ} {D δ esc : ℝ}
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]

/-- The exact dense event-mass implication used after Proposition 4.4 in
Theorem 4.1. The family and reference are actual inputs of the same class. -/
theorem dense_charge_of_uniform_hellinger
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure C) [IsProbabilityMeasure ν]
    {S : Set (Input d D δ esc)} (I : C → S) (J : S)
    (hI : Measurable fun p : C × PositiveQuery d => (I p.1).val.positiveOracle p.2)
    (hterm : positiveTerminatesOn A μ S)
    {W : C → Set (PositiveQuery d)}
    (hW : MeasurableSet {p : C × PositiveQuery d | p.2 ∈ W p.1})
    {Γ : C → Set (Euc d)} (hΓ : MeasurableSet {p : C × Euc d | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, (I c).val.positiveOracle q = J.val.positiveOracle q)
    {eps tail K : ℝ} (htail : 0 < tail)
    (hρ : ∀ q, ν {c | q ∈ W c} ≤ ENNReal.ofReal (3/K))
    (hu : ∀ x, ν {c | x ∈ Γ c} ≤ ENNReal.ofReal tail)
    (ha : ∀ c, mass eps tail/2 ≤ (I c).val.target.real (Γ c))
    (hacc : ∀ c, SqrtDiffusion.squaredHellinger
      (I c).val.target (positiveOutput A μ (I c).val) ≤ eps^2) :
    ENNReal.ofReal (mass eps tail/16) ≤
      ENNReal.ofReal (3/K)*positiveCountOn A μ S := by
  let b := mass eps tail
  have hb : 0 < b := mass_pos htail
  have htailb : tail ≤ b/16 := by
    unfold b mass
    nlinarith
  by_contra hn
  have hno : ENNReal.ofReal (3/K)*positiveCountOn A μ S ≤ ENNReal.ofReal (b/16) :=
    (lt_of_not_ge hn).le
  have hcap : ENNReal.ofReal (3/K)*A.expectedCount J.val.positiveOracle μ +
      ENNReal.ofReal tail ≤ ENNReal.ofReal (b/8) := by
    calc
      _ ≤ ENNReal.ofReal (3/K)*positiveCountOn A μ S + ENNReal.ofReal tail :=
        add_le_add (mul_le_mul_right (positive_expectedCount_le_countOn A μ S J) _) le_rfl
      _ ≤ ENNReal.ofReal (b/16) + ENNReal.ofReal (b/16) :=
        add_le_add hno (ENNReal.ofReal_le_ofReal htailb)
      _ = ENNReal.ofReal (b/8) := by
        rw [← ENNReal.ofReal_add (show 0 ≤ b/16 by positivity) (by positivity)]
        congr 1
        ring
  obtain ⟨c, hΓc, _, hout⟩ :=
    A.exists_small_output_mass J.val.measurable_positiveOracle hI hW hΓ hagree hρ hu
      (hterm J) (show 0 ≤ b/8 by positivity) hcap
  change (positiveOutput A μ (I c).val).real (Γ c) ≤ b/8 at hout
  have hsep := (half_eighth_root_gap hb.le (ha c) hout).trans
    (ConditionalHellinger.event_root_gap_le (I c).val.target
      (positiveOutput A μ (I c).val) hΓc)
  have hsmall := hsep.trans (hacc c)
  unfold b mass at hsmall
  linarith [sq_nonneg eps]

end DiffusionLower.Dense.RevisedCalibration
