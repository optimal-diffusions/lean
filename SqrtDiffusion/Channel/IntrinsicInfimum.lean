import SqrtDiffusion.Channel.IntrinsicDimension
open MeasureTheory Set
open scoped ENNReal NNReal
namespace SqrtDiffusion.Channel
variable {X : Type*} [PseudoEMetricSpace X]
lemma le_intrinsicDimension_of_le_covers (d : ℕ) (t : ℝ) (A : Set X) (L : ℝ)
    (hd : L ≤ max 1 (d:ℝ))
    (hcov : ∀ r : ℝ≥0, 0 < r → ENNReal.ofReal L ≤ max 1 (coveringDimensionCost t r A)) :
    L ≤ intrinsicDimension d t A := by
  have h1 : ENNReal.ofReal L ≤ max 1 (d:ℝ≥0∞) := by
    have h := ENNReal.ofReal_le_ofReal hd
    simpa only [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_natCast] using h
  have h2 : ENNReal.ofReal L ≤ max 1 (⨅ r : {r : ℝ≥0 // 0 < r}, coveringDimensionCost t r.1 A) := by
    by_cases hL : ENNReal.ofReal L ≤ 1
    · exact hL.trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      apply le_iInf
      intro r
      exact (le_max_iff.mp (hcov r.1 r.2)).resolve_left hL
  have h : ENNReal.ofReal L ≤ intrinsicDimensionENN d t A := by
    rw [intrinsicDimensionENN, max_min_distrib_left]
    exact le_min h1 h2
  exact (ENNReal.ofReal_le_iff_le_toReal (intrinsicDimensionENN_ne_top d t A)).mp h
end SqrtDiffusion.Channel
