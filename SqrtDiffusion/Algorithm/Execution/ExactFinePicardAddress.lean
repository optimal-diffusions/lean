import SqrtDiffusion.Algorithm.Execution.PicardRetainedStart
import SqrtDiffusion.Algorithm.Execution.ExactFineEulerAddress

/-! # Every source fine-address row, with its unchanged complete record -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (p : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0≤x) (hx1 : x≤p.hC)
variable (a : ExactFinePredictorAddress p x hx0 hx1)
variable {H : Type*} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (z : H → EuclideanSpace ℝ (Fin data.d))

omit [MeasurableSpace H] in
theorem exactFinePicardAddress_row_length (k : Fin p.common.J) (w : H) :
    (finePicardRow k (exactFineEulerAddressRecord p x hx0 hx1 a prior z w)).length = p.common.J-1 :=
  finePicardRow_length p.common.two_le_J _ _ (z w) (exactVarianceScore prior) p.common.J k w

omit [MeasurableSpace H] in
theorem exactFinePicardAddress_raw_slot (k : Fin p.common.J) (j : Fin (p.common.J-1)) (w : H) :
    ((exactFineEulerAddressRecord p x hx0 hx1 a prior z w).2.2)[1+k.val*(p.common.J-1)+j.val]? =
      some (scoreEvent (exactVarianceScore prior)
        (finePicardQuery p.common.two_le_J (exactFineEulerCell p x hx0 hx1 a).left
          (exactFineEulerCell p x hx0 hx1 a).length (z w)
          (Oracle.normalizedField (exactVarianceScore prior) (exactFineEulerCell p x hx0 hx1 a).left (z w))
          (exactVarianceScore prior) k j)) :=
  finePicardRow_raw_slot p.common.two_le_J _ _ (z w) (exactVarianceScore prior) p.common.J k j

omit [MeasurableSpace H] in
theorem exactFinePicardAddress_point (k : Fin p.common.J) (j : Fin (p.common.J-1)) (w : H) :
    (finePicardRawEvent k j (exactFineEulerAddressRecord p x hx0 hx1 a prior z w)).1.point =
      canonicalFinePicard prior p.common.two_le_J (exactFineEulerCell p x hx0 hx1 a).left
        (exactFineEulerCell p x hx0 hx1 a).length k
        (fineNode p.common.two_le_J (exactFineEulerCell p x hx0 hx1 a).left
          (exactFineEulerCell p x hx0 hx1 a).length j) (z w) :=
  finePicardRawEvent_point prior p.common.two_le_J _ _ p.common.J z k j w

theorem exactFinePicardAddress_point_map (μ : Measure H) (hp : MemLp id 2 prior)
    (hz : Measurable z) (k : Fin p.common.J) (j : Fin (p.common.J-1)) :
    (μ.map (exactFineEulerAddressRecord p x hx0 hx1 a prior z)).map
        (fun r => (finePicardRawEvent k j r).1.point) =
      (μ.map z).map (canonicalFinePicard prior p.common.two_le_J
        (exactFineEulerCell p x hx0 hx1 a).left (exactFineEulerCell p x hx0 hx1 a).length k
        (fineNode p.common.two_le_J (exactFineEulerCell p x hx0 hx1 a).left
          (exactFineEulerCell p x hx0 hx1 a).length j)) :=
  finePicard_history_point_map prior p.common.two_le_J _ _ p.common.J z μ hp hz k j

omit [MeasurableSpace H] in
theorem exactFinePicardAddress_query_domain (k : Fin p.common.J) (j : Fin (p.common.J-1)) (w : H) :
    let e := finePicardRawEvent k j (exactFineEulerAddressRecord p x hx0 hx1 a prior z w)
    e.1.time ∈ Set.Icc p.common.uMin p.common.uMax ∧ e.1.variance ∈ Set.Icc data.delta p.common.T := by
  have hs := exactFinePicardAddress_raw_slot p x hx0 hx1 a prior z k j w
  have he : finePicardRawEvent k j (exactFineEulerAddressRecord p x hx0 hx1 a prior z w) = _ :=
    finePicardRawEvent_actual p.common.two_le_J _ _ (z w) (exactVarianceScore prior) p.common.J k j w
  dsimp only
  rw [he]
  exact exactFineEulerAddress_query_domain p x hx0 hx1 a prior z w _
    (List.mem_map_of_mem (List.mem_of_getElem? hs))

end SqrtDiffusion.Algorithm.Execution
