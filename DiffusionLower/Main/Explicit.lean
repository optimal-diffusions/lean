import DiffusionLower.Main.Remainder
import DiffusionLower.Ambiguity.Necessity
import DiffusionLower.Dense.Main
import DiffusionLower.Reduction.FirstQuery

/-!
# Remainder-free explicit lower bound

Source: `main_lower.tex`, Theorem `thm:explicit`, Equation `eq:explicit`.
The actual M2 necessary score-accuracy bound and the actual M4 dense bound
combine with the first-query obstruction at arbitrarily small positive
accuracy. Each KL orientation requires only its own uniform-risk hypothesis.
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace DiffusionLower.Explicit
noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The forward-KL form of the explicit lower bound. Both conclusions use
absolute constants, and the expected query count may be infinite. -/
theorem forward_explicit
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 ≤ esc)
    (heps : 0 < eps) (heps' : eps ≤ accuracyCutoff)
    (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps^2)) :
    esc ≤ scoreCoefficient * eps / Real.sqrt (Ambiguity.ambiguityScale d D δ (eps^2)) ∧
      ENNReal.ofReal (queryConstant*max 1 (D*esc^2/eps^2)) ≤
        uniformCount A μ D δ esc := by
  have hd2 : 2 ≤ d := by
    exact_mod_cast dimensionThreshold_ge_two.trans (hD.trans hDd)
  have hd : 0 < d := by omega
  have hD1 : 1 ≤ D := by linarith [dimensionThreshold_ge_two]
  have hscore : esc ≤ scoreCoefficient * eps /
      Real.sqrt (Ambiguity.ambiguityScale d D δ (eps^2)) :=
    Ambiguity.necessary_score_accuracy_of_uniform_risk hd hD1 hDd hδ hδ1 hesc
      heps (heps'.trans accuracyCutoff_le_ambiguity) A μ (Or.inl hrisk)
  refine ⟨hscore, ?_⟩
  by_cases hrem : Dense.remainder D ≤ eps^2
  · apply le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right queryConstant_le_dense_half
        (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))))
    exact Dense.forward_query_lower_bound_of_remainder_le A μ
      (dimensionThreshold_ge_dense.trans hD) hDd hδ hδ1 hesc heps
      (heps'.trans accuracyCutoff_le_dense) hrem hterm hrisk
  · apply le_trans (ENNReal.ofReal_le_ofReal
      (small_remainder_count_bound hD hDd hδ hδ1 heps (lt_of_not_ge hrem) hesc hscore))
    exact first_query_forwardKL A μ hd2 hD1 hδ hδ1 hterm hrisk heps.le
      (heps'.trans accuracyCutoff_le_sixteenth)

/-- The reverse-KL form of the explicit lower bound, with the same absolute
constants as the forward orientation. -/
theorem reverse_explicit
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc eps : ℝ} (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hesc : 0 ≤ esc)
    (heps : 0 < eps) (heps' : eps ≤ accuracyCutoff)
    (hterm : TerminatesAS A μ D δ esc)
    (hrisk : uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps^2)) :
    esc ≤ scoreCoefficient * eps / Real.sqrt (Ambiguity.ambiguityScale d D δ (eps^2)) ∧
      ENNReal.ofReal (queryConstant*max 1 (D*esc^2/eps^2)) ≤
        uniformCount A μ D δ esc := by
  have hd2 : 2 ≤ d := by
    exact_mod_cast dimensionThreshold_ge_two.trans (hD.trans hDd)
  have hd : 0 < d := by omega
  have hD1 : 1 ≤ D := by linarith [dimensionThreshold_ge_two]
  have hscore : esc ≤ scoreCoefficient * eps /
      Real.sqrt (Ambiguity.ambiguityScale d D δ (eps^2)) :=
    Ambiguity.necessary_score_accuracy_of_uniform_risk hd hD1 hDd hδ hδ1 hesc
      heps (heps'.trans accuracyCutoff_le_ambiguity) A μ (Or.inr hrisk)
  refine ⟨hscore, ?_⟩
  by_cases hrem : Dense.remainder D ≤ eps^2
  · apply le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right queryConstant_le_dense_half
        (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))))
    exact Dense.reverse_query_lower_bound_of_remainder_le A μ
      (dimensionThreshold_ge_dense.trans hD) hDd hδ hδ1 hesc heps
      (heps'.trans accuracyCutoff_le_dense) hrem hterm hrisk
  · apply le_trans (ENNReal.ofReal_le_ofReal
      (small_remainder_count_bound hD hDd hδ hδ1 heps (lt_of_not_ge hrem) hesc hscore))
    exact first_query_reverseKL A μ hd2 hD1 hδ hδ1 hterm hrisk heps.le
      (heps'.trans accuracyCutoff_le_sixteenth)

/-- Source-facing M6.1 package. One fixed choice of positive absolute constants
works for every dimension, accuracy, measurable probability seed space,
adaptive algorithm and fixed KL orientation. -/
theorem explicit :
    ∃ d0 c C esc0 eps0 : ℝ,
      0 < d0 ∧ 2 ≤ d0 ∧ 0 < c ∧ 0 < C ∧ 0 < esc0 ∧
      0 < eps0 ∧ eps0 ≤ 1/16 ∧
      ∀ (d : ℕ) (D δ esc eps : ℝ), d0 ≤ D → D ≤ d →
        0 < δ → δ ≤ 1 → 0 ≤ esc → esc ≤ esc0 → 0 < eps → eps ≤ eps0 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (Query d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ], TerminatesAS A μ D δ esc →
          (uniformForwardKL A μ D δ esc ≤ ENNReal.ofReal (eps^2) →
            esc ≤ C*eps/Real.sqrt (Ambiguity.ambiguityScale d D δ (eps^2)) ∧
              ENNReal.ofReal (c*max 1 (D*esc^2/eps^2)) ≤ uniformCount A μ D δ esc) ∧
          (uniformReverseKL A μ D δ esc ≤ ENNReal.ofReal (eps^2) →
            esc ≤ C*eps/Real.sqrt (Ambiguity.ambiguityScale d D δ (eps^2)) ∧
              ENNReal.ofReal (c*max 1 (D*esc^2/eps^2)) ≤ uniformCount A μ D δ esc) := by
  refine ⟨dimensionThreshold, queryConstant, scoreCoefficient, 1, accuracyCutoff,
    by linarith [dimensionThreshold_ge_two], dimensionThreshold_ge_two,
    queryConstant_pos, scoreCoefficient_pos, by norm_num,
    accuracyCutoff_pos, accuracyCutoff_le_sixteenth, ?_⟩
  intro d D δ esc eps hD hDd hδ hδ1 hesc _ heps heps' Ω _ A μ _ hterm
  constructor
  · intro hrisk
    exact forward_explicit A μ hD hDd hδ hδ1 hesc heps heps' hterm hrisk
  · intro hrisk
    exact reverse_explicit A μ hD hDd hδ hδ1 hesc heps heps' hterm hrisk

end
end DiffusionLower.Explicit
