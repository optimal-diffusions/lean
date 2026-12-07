import SqrtDiffusion.Predictor.NovemberCausalTapeBounds

/-! The complement of first failure contains exactly the records for which
the shared cache and all paid predictor tests pass. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal.FixedPredictorData
variable {X : Type*} {ι : Type} [Fintype ι] {r : ℕ}
local notation "V" => EuclideanSpace ℝ ι

theorem notMem_badRun_iff_all_tests
    (d : FixedPredictorData X V r) (prior : Measure V) [IsProbabilityMeasure prior]
    {n : ℕ} (x : X × (Fin n → V)) (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) :
    x ∉ d.badRun prior cacheCut locCut scoreCut n ↔ x.1 ∈ d.cacheStart prior cacheCut ∧
      ∀ i : Fin n, tapeNode i x ∉ d.bad prior locCut scoreCut i.val := by
  constructor
  · intro h
    have hc : x.1 ∈ d.cacheStart prior cacheCut := by
      by_contra hnot
      exact h (Or.inl hnot)
    refine ⟨hc, ?_⟩
    intro i hi
    apply h
    exact Or.inr ⟨hc, mem_iUnion.mpr ⟨i, by simpa only [tapeFailure, i.isLt, dite_true,
      mem_preimage] using hi⟩⟩
  · rintro ⟨hc,ht⟩ (h | ⟨_,h⟩)
    · exact h hc
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ht i (by simpa only [tapeFailure, i.isLt, dite_true, mem_preimage] using hi)

end SqrtDiffusion.Predictor.NovemberCausal.FixedPredictorData
