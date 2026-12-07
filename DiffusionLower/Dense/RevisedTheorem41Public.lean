import DiffusionLower.Dense.RevisedTheorem41

/-!
# Public current-manuscript Section 4 endpoint: measurable oracles

The query set is (0, infinity) times the ambient Euclidean space and the
loss guarantee is uniform over all admissible priors and fixed measurable
score fields. The same construction of dense books from the current PDF
appears in the proof, not the older local-dimension construction.
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace DiffusionLower.Dense.Revised

/-- The quantitative expected-query statement of current Theorem 4.1
for the full measurable class; the optional Lipschitz subclass is an
independent interface. -/
theorem measurable_accuracy_dependent :
    ∃ d₀ : ℕ, ∃ cQuery cTail CTail esc₀ eps₀ : ℝ,
      1 ≤ d₀ ∧ 0 < cQuery ∧ 0 < cTail ∧ 0 < CTail ∧ 0 < esc₀ ∧ 0 < eps₀ ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (δ esc eps : ℝ), 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ esc₀ → 0 < eps → eps ≤ eps₀ →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S : Set (Input d (d:ℝ) δ esc) := Set.univ
          positiveTerminatesOn A μ S →
          positiveSquaredHellingerOn A μ S ≤ eps^2 →
          ENNReal.ofReal (cQuery*max 1 ((d:ℝ)*esc^2/
            (eps^2+CTail*Real.exp (-cTail*(d:ℝ))))) ≤ positiveCountOn A μ S := by
  obtain ⟨d₀, h₀, hd⟩ := exists_dense_dimension_threshold
  refine ⟨d₀, countConstant, tailRate, 2, 1, 1/16, h₀, countConstant_pos, tailRate_pos,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro d hD δ esc eps hδ hδ' _ _ he he' Ω _ A μ _ S hTerm hAcc
  obtain ⟨hD1,hD2,hD3⟩ := hd d hD
  have hdp : 0 < d := h₀.trans hD
  exact accuracy_dependent_of_membership hdp hD1 hD2 hD3 hδ hδ' he he' A μ Set.univ
    (fun _ => Set.mem_univ _) (Set.mem_univ _) (fun _ _ _ _ => Set.mem_univ _) hTerm hAcc

end DiffusionLower.Dense.Revised
