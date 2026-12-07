import SqrtDiffusion.Algorithm.Execution.CoarsePicardRows
import SqrtDiffusion.Algorithm.Execution.CanonicalPicardPerturbation

/-! # Canonical Picard identity at every actually reached coarse raw slot -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar eps L ell : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

theorem coarsePicardRawEvent_canonical (k : ℕ) (w : H)
    (hk : coarsePicardReach k (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))
    (i j : Fin J) :
    coarsePicardRawEvent k i j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w) =
      scoreEvent (exactVarianceScore prior)
        (⟨coarseNode hJ s h i j,
          canonicalCoarsePicard prior hJ s h k (coarseNode hJ s h i j) (z w)⟩ :
            Oracle.ScoreEvaluation (ι := ι)) := by
  rw [coarsePicardRawEvent_actual hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs k w hk]
  simp only [coarseNodeQuery, coarseStoredRecurrence_eq_picard,
    normalizedField_exactVarianceScore, canonicalCoarsePicard]

theorem coarsePicardRawEvent_point (k : ℕ) (w : H)
    (hk : coarsePicardReach k (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))
    (i j : Fin J) :
    (coarsePicardRawEvent k i j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)).1.point =
      canonicalCoarsePicard prior hJ s h k (coarseNode hJ s h i j) (z w) := by
  rw [coarsePicardRawEvent_canonical prior hJ s h Cstar eps L ell z g0 g1 gs k w hk]
  rfl

theorem coarsePicardRawEvent_time (k : ℕ) (w : H)
    (hk : coarsePicardReach k (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))
    (i j : Fin J) :
    (coarsePicardRawEvent k i j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)).1.time =
      coarseNode hJ s h i j := by
  rw [coarsePicardRawEvent_canonical prior hJ s h Cstar eps L ell z g0 g1 gs k w hk]
  rfl

theorem coarsePicardRawEvent_answer (k : ℕ) (w : H)
    (hk : coarsePicardReach k (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))
    (i j : Fin J) :
    let e := coarsePicardRawEvent k i j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)
    e.2 = exactVarianceScore prior e.1.variance e.1.physicalPoint := by
  rw [coarsePicardRawEvent_canonical prior hJ s h Cstar eps L ell z g0 g1 gs k w hk]
  rfl

section Measurable
variable [MeasurableSpace H]
omit [Fintype ι] in
theorem measurable_coarsePicardPoint (k : ℕ) (i j : Fin J) :
    Measurable (fun r : CoarseEulerRecord H J ι => (coarsePicardRawEvent k i j r).1.point) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time,q.point)) := comap_measurable _
  exact (hq.comp (measurable_coarsePicardRawEvent k i j).fst).snd

omit [Fintype ι] in
theorem measurable_coarsePicardTime (k : ℕ) (i j : Fin J) :
    Measurable (fun r : CoarseEulerRecord H J ι => (coarsePicardRawEvent k i j r).1.time) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time,q.point)) := comap_measurable _
  exact (hq.comp (measurable_coarsePicardRawEvent k i j).fst).fst
end Measurable

end SqrtDiffusion.Algorithm.Execution
