import DiffusionLower.CurrentManuscript.OracleRegularity
import DiffusionLower.Dense.RevisedSpatialRegularity

/-! A single absolute spatial coefficient for both actual codebook oracles,
their exact scores, and the reference score (Appendix S).
-/

noncomputable section
open MeasureTheory

namespace DiffusionLower.CurrentManuscript

private theorem bounded_score_common {d : ℕ} (ν : Measure (Euc d)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt d) {C t : ℝ} (hC : 4 ≤ C) (ht : 0 < t) (x y : Euc d) :
    ‖exactScore ν t x - exactScore ν t y‖ ≤ (t⁻¹ + C * d / t ^ 2) * ‖x - y‖ := by
  have hh := norm_sub_exactPhysicalScore_le ν (Real.sqrt_nonneg _) ht hν x y
  rw [Real.sq_sqrt (Nat.cast_nonneg d)] at hh
  apply hh.trans
  gcongr

/-- The coefficient is fixed before dimension, codebook sizes, score error,
mixture weight, likelihood cutoff, loss threshold, variance, and query points. -/
theorem exists_common_codebook_lipschitz :
    ∃ C : ℝ, 0 < C ∧
      (∀ (d n : ℕ) (_hd : 1 ≤ d) (_hn : 0 < n) (S : SquareRoot.Revised.Cloud d n)
        (esc t : ℝ), 0 < t → ∀ x y : Euc d,
        ‖pointwiseOracle S esc t x - pointwiseOracle S esc t y‖ ≤ (t⁻¹ + C * d / t ^ 2) * ‖x - y‖ ∧
        ‖exactScore (SquareRoot.Revised.mixturePrior S) t x -
          exactScore (SquareRoot.Revised.mixturePrior S) t y‖ ≤ (t⁻¹ + C * d / t ^ 2) * ‖x - y‖) ∧
      (∀ (d M : ℕ), 1 ≤ d → 1 ≤ M → ∀ (B : Dense.Revised.Book d M)
        (β K E t : ℝ), 0 ≤ β → β ≤ 1 / 2 → 0 < K → 0 < t → ∀ x y : Euc d,
        ‖Dense.Revised.oracle B β K E t x - Dense.Revised.oracle B β K E t y‖ ≤
          (t⁻¹ + C * d / t ^ 2) * ‖x - y‖ ∧
        ‖exactScore (Dense.Revised.prior B β) t x - exactScore (Dense.Revised.prior B β) t y‖ ≤
          (t⁻¹ + C * d / t ^ 2) * ‖x - y‖) ∧
      (∀ (d : ℕ), 1 ≤ d → ∀ t : ℝ, 0 < t → ∀ x y : Euc d,
        ‖exactScore (Cloud.Revised.reference d) t x - exactScore (Cloud.Revised.reference d) t y‖ ≤
          (t⁻¹ + C * d / t ^ 2) * ‖x - y‖) := by
  obtain ⟨M, hM, hχ⟩ := Dense.exists_bound_deriv_cutoff
  let C := max (12 + 32 * M) (4 + Dense.Revised.correctionDerivativeConstant)
  have hs : 12 + 32 * M ≤ C := le_max_left _ _
  have hdense : 4 + Dense.Revised.correctionDerivativeConstant ≤ C := le_max_right _ _
  have hC4 : 4 ≤ C := by linarith
  refine ⟨C, by linarith, ?_, ?_, ?_⟩
  · intro d n hd hn S esc t ht x y
    let := SquareRoot.Revised.isProbabilityMeasure_mixturePrior hd hn S
    constructor
    · apply (pointwiseOracle_lipschitz (esc := esc) hd hn S ht hM hχ x y).trans
      gcongr
    · exact bounded_score_common _ (SquareRoot.Revised.ae_norm_mixturePrior_le S) hC4 ht x y
  · intro d J hd hJ B β K E t hβ hβ' hK ht x y
    let := Dense.Revised.isProbabilityMeasure_prior (show 0 < d by omega) hJ B hβ (by linarith)
    constructor
    · apply (Dense.Revised.norm_sub_oracle_le (show 0 < d by omega) hJ B hβ hβ' hK ht E x y).trans
      gcongr
    · exact bounded_score_common _ (Dense.Revised.ae_norm_prior_le B β) hC4 ht x y
  · intro d hd t ht x y
    let := Cloud.Revised.isProbabilityMeasure_reference (show 0 < d by omega)
    exact bounded_score_common _ (Cloud.Revised.ae_norm_reference_le d) hC4 ht x y

end DiffusionLower.CurrentManuscript
