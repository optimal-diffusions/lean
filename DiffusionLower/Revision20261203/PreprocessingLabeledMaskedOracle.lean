import DiffusionLower.Revision20261203.PreprocessingLabeledLowPointwise

/-! The actual public reference execution for Remark 3.8. Unexposed
book corrections are replaced by zero, not by a new private sample.
The only possible discrepancy is the selected unexposed book's own
visible payload correction. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1600000

variable {I : Type*} [Fintype I] [DecidableEq I] {r m M : ℕ}

def actualLabeledDenseMaskedField (books : I → Dense.Revised.Book m M)
    (seen : Finset I) (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ)
    (t : ℝ) (y : Euc (r+m)) : Euc (r+m) :=
  let p := physicalBlockSplit r m y
  let b := exactScore (Cloud.Revised.reference m) t p.2
  physical_score_join (denseLabelReferenceScore c t p.1)
    (b+ζ t • ∑ i ∈ seen, ψ (denseLabelWeight c T p.1 i) •
      (Dense.Revised.oracle (books i) β K E t p.2-b))

omit [DecidableEq I] in
theorem actualLabeledDenseMasked_eq_of_seen_books (books books' : I → Dense.Revised.Book m M)
    (seen : Finset I) (h : ∀ i ∈ seen, books i=books' i)
    (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ) (t : ℝ) (y : Euc (r+m)) :
    actualLabeledDenseMaskedField books seen c T β K E ψ ζ t y =
      actualLabeledDenseMaskedField books' seen c T β K E ψ ζ t y := by
  let p := physicalBlockSplit r m y
  let b := exactScore (Cloud.Revised.reference m) t p.2
  let F := fun (C : I → Dense.Revised.Book m M) (i : I) =>
    ψ (denseLabelWeight c T p.1 i) • (Dense.Revised.oracle (C i) β K E t p.2-b)
  have hF : (∑ i ∈ seen, F books i)=(∑ i ∈ seen, F books' i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [F,h i hi]
  exact congrArg (fun v : Euc m => physical_score_join (denseLabelReferenceScore c t p.1) (b+ζ t • v)) hF

def actualLabeledUnseenQuerySet (books : I → Dense.Revised.Book m M) (seen : Finset I)
    (c : I → Euc r) (T β K E : ℝ) : Set (Query (r+m)) :=
  {q | ∃ i ∉ seen, denseLabelSelected c T (physicalBlockSplit r m q.2).1=some i ∧
    Dense.Revised.oracle (books i) β K E q.1 (physicalBlockSplit r m q.2).2 ≠
      exactScore (Cloud.Revised.reference m) q.1 (physicalBlockSplit r m q.2).2}

omit [DecidableEq I] in
theorem actualLabeledDense_eq_masked_off_unseen (books : I → Dense.Revised.Book m M)
    (seen : Finset I) (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ)
    (hψ : ∀ w≤1/2, ψ w=0) (q : Query (r+m))
    (hq : q ∉ actualLabeledUnseenQuerySet books seen c T β K E) :
    actualLabeledDenseField books c T β K E ψ ζ q.1 q.2 =
      actualLabeledDenseMaskedField books seen c T β K E ψ ζ q.1 q.2 := by
  unfold actualLabeledDenseField actualLabeledDenseApprox actualLabeledDenseMaskedField
  let p := physicalBlockSplit r m q.2
  let b := exactScore (Cloud.Revised.reference m) q.1 p.2
  let F := fun i => ψ (denseLabelWeight c T p.1 i) • (Dense.Revised.oracle (books i) β K E q.1 p.2-b)
  change physical_score_join (denseLabelReferenceScore c q.1 p.1) (b+ζ q.1 • ∑ i, F i)=
    physical_score_join (denseLabelReferenceScore c q.1 p.1) (b+ζ q.1 • ∑ i ∈ seen, F i)
  have hSum : (∑ i, F i)=∑ i ∈ seen, F i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ seen)
    intro i _ hi
    by_cases H : 1/2<denseLabelWeight c T p.1 i
    · have hq' : Dense.Revised.oracle (books i) β K E q.1 p.2=b := by
        by_contra hh
        apply hq
        exact ⟨i,hi,(denseLabelSelected_eq_some c T p.1 i).2 H,hh⟩
      unfold F
      rw [hq',sub_self,smul_zero]
    · unfold F
      rw [hψ _ (le_of_not_gt H),zero_smul]
  rw [hSum]

end
end DiffusionLower.Revision20261203
