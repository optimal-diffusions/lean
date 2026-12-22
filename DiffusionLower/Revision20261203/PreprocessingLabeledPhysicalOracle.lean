import DiffusionLower.Revision20261203.PreprocessingLabeledRetainedInput
import DiffusionLower.Revision20261203.PreprocessingLabeledJointBorel

/-! The actual dense input's smooth score is exactly the paid oracle
at every positive query time after physical dilation, including the
queries strictly below the terminal variance. -/
open MeasureTheory Set

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I : Type*} [Fintype I] {r m M : ℕ}

theorem native_dense_positive_query_literal_cutoffs
    (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (T β K E : ℝ) (q : Query (r+m)) (hq : 0<q.1) :
    denseMaskedBorel Finset.univ c T β K E concreteLabeledSpatialGate
      (concreteLabeledTimeGate T) books q =
      fixedGateDenseRawField c books T β K E q.1 q.2 := by
  simp only [denseMaskedBorel,ite_eq_left hq,fixedGateDenseRawField,actualLabeledDenseBorel]

theorem physical_dense_labeled_score_exact_all_positive
    (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (T β K E : ℝ) {δ t : ℝ} (hδ : 0<δ) (ht : 0<t) (x : Euc (r+m)) :
    Cloud.dilateField (Real.sqrt δ) (fixedGateDenseRawField c books T β K E) t x =
      (Real.sqrt δ)⁻¹ • denseMaskedBorel Finset.univ c T β K E concreteLabeledSpatialGate
        (concreteLabeledTimeGate T) books (t/δ,(Real.sqrt δ)⁻¹ • x) := by
  rw [Cloud.dilateField,Real.sq_sqrt hδ.le,
    native_dense_positive_query_literal_cutoffs c books T β K E _ (div_pos ht hδ)]

end
end DiffusionLower.Revision20261203
