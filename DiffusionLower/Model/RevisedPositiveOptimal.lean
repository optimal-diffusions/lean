import DiffusionLower.Model.PositiveQueries

/-! Literal positive-query target-first optimal cost of Section 6.2. -/
open MeasureTheory
open scoped ENNReal

namespace DiffusionLower

universe u

variable {d : ℕ} {D δ esc : ℝ}

/-- Actual attainable forward costs on the chosen class. The seed space,
algorithm and seed law are selected independently of every admissible input. -/
def positiveAttainableForwardCost (S : Set (Input d D δ esc)) (eps : ℝ) (q : ℝ≥0∞) : Prop :=
  ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω),
    letI := mΩ
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      ∃ A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d),
        positiveTerminatesOn A μ S ∧ positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) ∧
        q = positiveCountOn A μ S

noncomputable def positiveForwardOptimalCount (S : Set (Input d D δ esc)) (eps : ℝ) : ℝ≥0∞ :=
  sInf {q | positiveAttainableForwardCost.{u} S eps q}

theorem le_positiveForwardOptimalCount (S : Set (Input d D δ esc)) (eps : ℝ) {q : ℝ≥0∞}
    (h : ∀ (Ω : Type u) [MeasurableSpace Ω]
      (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
      (μ : Measure Ω) [IsProbabilityMeasure μ],
      positiveTerminatesOn A μ S → positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) →
      q ≤ positiveCountOn A μ S) :
    q ≤ positiveForwardOptimalCount.{u} S eps := by
  apply le_sInf
  rintro _ ⟨Ω,mΩ,μ,hμ,A,hTerm,hKL,rfl⟩
  exact @h Ω mΩ A μ hμ hTerm hKL

theorem positiveForwardOptimalCount_le (S : Set (Input d D δ esc)) (eps : ℝ)
    (Ω : Type u) [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hTerm : positiveTerminatesOn A μ S) (hKL : positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2)) :
    positiveForwardOptimalCount.{u} S eps ≤ positiveCountOn A μ S :=
  sInf_le ⟨Ω,inferInstance,μ,inferInstance,A,hTerm,hKL,rfl⟩

end DiffusionLower
