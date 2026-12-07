import DiffusionLower.Model.Class

/-!
# Optimal counts over the original oracle algorithms

The source `q^star` in Section 6 is an infimum of actual uniform expected
counts. At an arbitrary universe `u`, the definitions below range over every
seed type in `Type u`, every measurable structure, every probability seed law,
and every original `Algorithm` satisfying termination and the uniform risk
bound. No fixed seed space or standard-Borel restriction is imposed.

The infimum is ENNReal-valued, so it is infinity if no algorithm is feasible.
The definitions are universe indexed; no universe-independence claim is made.
Independent contract review: sec6_branch_audit, PASS; coordinator release:
root, 2026-10-17.
-/

open MeasureTheory
open scoped ENNReal
universe u

namespace DiffusionLower

/-- Actual attainable costs in target-first KL, over all seed spaces in the
arbitrary universe `u`. The algorithm and law are fixed before the input. -/
def attainableForwardCost (d : ℕ) (D δ esc eps : ℝ) (q : ℝ≥0∞) : Prop :=
  ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω),
    letI := mΩ
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      ∃ alg : Algorithm Ω (Query d) (Euc d) (Euc d),
        TerminatesAS alg μ D δ esc ∧
        uniformForwardKL alg μ D δ esc ≤ ENNReal.ofReal (eps ^ 2) ∧
        q = uniformCount alg μ D δ esc

/-- Actual attainable costs in output-first KL, with the same unrestricted
universe-indexed seed-space convention. -/
def attainableReverseCost (d : ℕ) (D δ esc eps : ℝ) (q : ℝ≥0∞) : Prop :=
  ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω),
    letI := mΩ
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      ∃ alg : Algorithm Ω (Query d) (Euc d) (Euc d),
        TerminatesAS alg μ D δ esc ∧
        uniformReverseKL alg μ D δ esc ≤ ENNReal.ofReal (eps ^ 2) ∧
        q = uniformCount alg μ D δ esc

/-- Section 6's target-first optimal query count `q^star`, with all seed
spaces in an arbitrary fixed universe. Infeasibility gives infinity. -/
noncomputable def forwardOptimalCount (d : ℕ) (D δ esc eps : ℝ) : ℝ≥0∞ :=
  sInf {q | attainableForwardCost.{u} d D δ esc eps q}

/-- The analogous output-first optimal count. -/
noncomputable def reverseOptimalCount (d : ℕ) (D δ esc eps : ℝ) : ℝ≥0∞ :=
  sInf {q | attainableReverseCost.{u} d D δ esc eps q}

/-- A universal lower bound on actual feasible algorithms bounds the
infimum, even when there is no feasible algorithm. -/
theorem le_forwardOptimalCount {d : ℕ} {D δ esc eps : ℝ} {a : ℝ≥0∞}
    (h : ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω),
      letI := mΩ
      ∀ (μ : Measure Ω), IsProbabilityMeasure μ →
        ∀ alg : Algorithm Ω (Query d) (Euc d) (Euc d),
          TerminatesAS alg μ D δ esc →
          uniformForwardKL alg μ D δ esc ≤ ENNReal.ofReal (eps ^ 2) →
          a ≤ uniformCount alg μ D δ esc) :
    a ≤ forwardOptimalCount.{u} d D δ esc eps := by
  apply le_sInf
  rintro q ⟨Ω, mΩ, μ, hμ, alg, hterm, hrisk, rfl⟩
  exact h Ω mΩ μ hμ alg hterm hrisk

theorem le_reverseOptimalCount {d : ℕ} {D δ esc eps : ℝ} {a : ℝ≥0∞}
    (h : ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω),
      letI := mΩ
      ∀ (μ : Measure Ω), IsProbabilityMeasure μ →
        ∀ alg : Algorithm Ω (Query d) (Euc d) (Euc d),
          TerminatesAS alg μ D δ esc →
          uniformReverseKL alg μ D δ esc ≤ ENNReal.ofReal (eps ^ 2) →
          a ≤ uniformCount alg μ D δ esc) :
    a ≤ reverseOptimalCount.{u} d D δ esc eps := by
  apply le_sInf
  rintro q ⟨Ω, mΩ, μ, hμ, alg, hterm, hrisk, rfl⟩
  exact h Ω mΩ μ hμ alg hterm hrisk

/-- An actual feasible sampler supplies an upper bound on the infimum.
An output law without an original oracle algorithm is not a witness. -/
theorem forwardOptimalCount_le {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (alg : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hterm : TerminatesAS alg μ D δ esc)
    (hrisk : uniformForwardKL alg μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    forwardOptimalCount.{u} d D δ esc eps ≤ uniformCount alg μ D δ esc := by
  apply sInf_le
  exact ⟨Ω, inferInstance, μ, inferInstance, alg, hterm, hrisk, rfl⟩

theorem reverseOptimalCount_le {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (alg : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hterm : TerminatesAS alg μ D δ esc)
    (hrisk : uniformReverseKL alg μ D δ esc ≤ ENNReal.ofReal (eps ^ 2)) :
    reverseOptimalCount.{u} d D δ esc eps ≤ uniformCount alg μ D δ esc := by
  apply sInf_le
  exact ⟨Ω, inferInstance, μ, inferInstance, alg, hterm, hrisk, rfl⟩

end DiffusionLower
