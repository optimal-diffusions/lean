import DiffusionLower.SquareRoot.RevisedConstruction
import DiffusionLower.Cloud.RevisedSupport
import DiffusionLower.Dense.RevisedSupport

/-! Exact topological support of the current half-reference codebook prior,
including the boundary of the closed public ball. -/

noncomputable section
open MeasureTheory Metric
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised

theorem support_mixturePrior {d n : ℕ} (hd : 0 < d) (S : Cloud d n) :
    (mixturePrior S).support = Cloud.Revised.publicBall d := by
  apply subset_antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closedBall
    filter_upwards [ae_norm_mixturePrior_le S] with y hy
    simpa only [mem_closedBall, dist_zero_right] using hy
  · rw [← Cloud.Revised.support_reference hd]
    have he : (((2 : ℝ≥0∞)⁻¹ • Cloud.Revised.reference d)).support =
        (Cloud.Revised.reference d).support := by
      rw [Measure.support_eq_forall_isOpen, Measure.support_eq_forall_isOpen]
      ext x
      change (∀ U : Set (Euc d), x ∈ U → IsOpen U →
        0 < (2 : ℝ≥0∞)⁻¹ * Cloud.Revised.reference d U) ↔ _
      have hhalf : 0 < (2 : ℝ≥0∞)⁻¹ := by norm_num
      simp only [ENNReal.mul_pos_iff, hhalf, true_and]
      rfl
    rw [← he]
    apply Measure.support_mono
    unfold mixturePrior
    gcongr
    exact Measure.le_add_right le_rfl

theorem support_physical_mixturePrior {d n : ℕ} (hd : 0 < d) {δ : ℝ}
    (hδ : 0 < δ) (S : Cloud d n) :
    (Cloud.dilate (Real.sqrt δ) (mixturePrior S)).support =
      Metric.closedBall 0 (Real.sqrt (δ * (d : ℝ))) :=
  Dense.Revised.support_dilate_ball hδ _ (support_mixturePrior hd S) (ae_norm_mixturePrior_le S)

end DiffusionLower.CurrentManuscript
