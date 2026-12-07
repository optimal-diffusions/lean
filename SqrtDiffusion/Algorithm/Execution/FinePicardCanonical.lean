import SqrtDiffusion.Algorithm.Execution.FinePicardRows

/-! # Actual fine raw events use the canonical kth Picard point -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h : ℝ) (K : ℕ) (z : H → EuclideanSpace ℝ ι)

theorem finePicardRawEvent_canonical (k : Fin K) (j : Fin (J-1)) (w : H) :
    finePicardRawEvent k j (fineEulerRecord prior hJ s h K z w) =
      scoreEvent (exactVarianceScore prior)
        (⟨fineNode hJ s h j, canonicalFinePicard prior hJ s h k (fineNode hJ s h j) (z w)⟩ :
          Oracle.ScoreEvaluation (ι := ι)) := by
  rw [fineEulerRecord, finePicardRawEvent_actual]
  simp only [finePicardQuery, normalizedField_exactVarianceScore, canonicalFinePicard]

theorem finePicardRawEvent_point (k : Fin K) (j : Fin (J-1)) (w : H) :
    (finePicardRawEvent k j (fineEulerRecord prior hJ s h K z w)).1.point =
      canonicalFinePicard prior hJ s h k (fineNode hJ s h j) (z w) := by
  rw [finePicardRawEvent_canonical]
  rfl

theorem finePicardRawEvent_time (k : Fin K) (j : Fin (J-1)) (w : H) :
    (finePicardRawEvent k j (fineEulerRecord prior hJ s h K z w)).1.time = fineNode hJ s h j := by
  rw [finePicardRawEvent_canonical]
  rfl

theorem finePicardRawEvent_answer (k : Fin K) (j : Fin (J-1)) (w : H) :
    let e := finePicardRawEvent k j (fineEulerRecord prior hJ s h K z w)
    e.2 = exactVarianceScore prior e.1.variance e.1.physicalPoint := by
  rw [finePicardRawEvent_canonical]
  rfl

section Measurable
variable [MeasurableSpace H]
omit [Fintype ι] in
theorem measurable_finePicardPoint (k : ℕ) (j : Fin (J-1)) :
    Measurable (fun r : FineEulerRecord H J ι => (finePicardRawEvent k j r).1.point) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time,q.point)) := comap_measurable _
  exact (hq.comp (measurable_finePicardRawEvent k j).fst).snd

omit [Fintype ι] in
theorem measurable_finePicardTime (k : ℕ) (j : Fin (J-1)) :
    Measurable (fun r : FineEulerRecord H J ι => (finePicardRawEvent k j r).1.time) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time,q.point)) := comap_measurable _
  exact (hq.comp (measurable_finePicardRawEvent k j).fst).fst

variable (μ : Measure H)

theorem finePicard_history_point_map (hp : MemLp id 2 prior) (hz : Measurable z)
    (k : Fin K) (j : Fin (J-1)) :
    (μ.map (fineEulerRecord prior hJ s h K z)).map
        (fun r => (finePicardRawEvent k j r).1.point) =
      (μ.map z).map (canonicalFinePicard prior hJ s h k (fineNode hJ s h j)) := by
  rw [Measure.map_map (measurable_finePicardPoint k j)
    (measurable_fineEulerRecord prior hJ s h K z hz),
    Measure.map_map (measurable_canonicalFinePicard prior hJ s h hp k _) hz]
  congr 1
  funext w
  exact finePicardRawEvent_point prior hJ s h K z k j w

theorem finePicard_history_recover (hz : Measurable z) :
    (μ.map (fineEulerRecord prior hJ s h K z)).map Prod.fst = μ := by
  rw [Measure.map_map measurable_fst (measurable_fineEulerRecord prior hJ s h K z hz)]
  exact Measure.map_id

theorem finePicard_history_mass (hz : Measurable z) :
    μ.map (fineEulerRecord prior hJ s h K z) Set.univ = μ Set.univ :=
  Measure.map_apply_of_aemeasurable (measurable_fineEulerRecord prior hJ s h K z hz).aemeasurable MeasurableSet.univ

theorem finePicard_history_event (hz : Measurable z)
    (k : Fin K) (j : Fin (J-1)) {B : Set (EuclideanSpace ℝ ι)} (hB : MeasurableSet B) :
    μ.map (fineEulerRecord prior hJ s h K z)
      {r | (finePicardRawEvent k j r).1.point ∈ B} =
      μ {w | canonicalFinePicard prior hJ s h k (fineNode hJ s h j) (z w) ∈ B} := by
  have hset : MeasurableSet {r : FineEulerRecord H J ι |
      (finePicardRawEvent k j r).1.point ∈ B} := (measurable_finePicardPoint k j) hB
  rw [Measure.map_apply (measurable_fineEulerRecord prior hJ s h K z hz) hset]
  congr 1
  ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, finePicardRawEvent_point]
end Measurable

end SqrtDiffusion.Algorithm.Execution
