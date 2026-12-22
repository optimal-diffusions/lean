import DiffusionLower.CurrentManuscript.TailInputPair

/-! Common complete-oracle obstructions for arbitrary positive-query algorithms. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

theorem CurrentTailPair.positive_output_eq {d : ℕ} {δ esc β h : ℝ}
    (W : CurrentTailPair d δ esc β h) {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) :
    positiveOutput A μ W.P=positiveOutput A μ W.Q := by
  have he : W.P.positiveOracle=W.Q.positiveOracle := by
    funext q
    change W.P.field q.val.1 q.val.2=W.Q.field q.val.1 q.val.2
    rw [W.same]
  unfold positiveOutput
  rw [he]

theorem CurrentTailPair.positive_tv_relation {d : ℕ} {δ esc β h ε : ℝ}
    (W : CurrentTailPair d δ esc β h) {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hP : W.P ∈ S) (hQ : W.Q ∈ S)
    (hacc : positiveTVOn A μ S ≤ ε) : h*β ≤ 16*ε := by
  have h1 := (positive_tv_le_on A μ S ⟨W.P,hP⟩).trans hacc
  have h2 := (positive_tv_le_on A μ S ⟨W.Q,hQ⟩).trans hacc
  simp only [← W.positive_output_eq A μ] at h2
  exact W.common_output_tv _ h1 h2

theorem CurrentTailPair.positive_hellinger_relation {d : ℕ} {δ esc β h ε : ℝ}
    (W : CurrentTailPair d δ esc β h) (hβ : 0 < β) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hP : W.P ∈ S) (hQ : W.Q ∈ S)
    (hacc : positiveSquaredHellingerOn A μ S ≤ ε^2) : h^2*β ≤ 3072*ε^2 := by
  have h1 := (positive_squaredHellinger_le_on A μ S ⟨W.P,hP⟩).trans hacc
  have h2 := (positive_squaredHellinger_le_on A μ S ⟨W.Q,hQ⟩).trans hacc
  simp only [← W.positive_output_eq A μ] at h2
  exact W.common_output_hellinger hβ hh hε _ h1 h2

end DiffusionLower.CurrentManuscript
