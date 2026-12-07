import SqrtDiffusion.Algorithm.Execution.ExactDispatchLaw
import SqrtDiffusion.Algorithm.Execution.FiniteListSumMeasurable

/-! # Actual false-decision observations on complete retained dispatch records

False decisions are not ordinary rejection flags or the full source first exception.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
variable {ι : Type*} [Fintype ι] {J : ℕ}
local notation "E" => EuclideanSpace ℝ ι

theorem measurable_coarseFalseReached (hJ : 2 ≤ J) (prior : Measure E) [IsProbabilityMeasure prior]
    (s h L ell : ℝ) :
    Measurable (fun q : E × CoarsePreparedResult J ι => CoarseFalseReached prior s h q.1 L ell q.2) := by
  have hF0 : Measurable (fun z : E => prefixF0 prior s z) :=
    (Tests.measurable_historyTestedFrobeniusSq prior (fun _ => s) (fun _ => 1) id id
      measurable_const measurable_const measurable_id measurable_id).sqrt
  have hx := Tests.measurable_historyExactEulerPoint prior (fun _ : E => s) (fun _ => Real.exp (3*h)) id
    measurable_const measurable_const measurable_id
  have hF1 : Measurable (fun z : E => prefixF1 prior s h z) :=
    (Tests.measurable_historyTestedFrobeniusSq prior (fun _ => s) (fun _ => Real.exp (3*h)) id _
      measurable_const measurable_const measurable_id hx).sqrt
  have hD := Tests.measurable_historyExactMixedTimeJeffreys prior (fun _ : E => s)
    (fun _ => Real.exp (3*h)) id measurable_const measurable_const measurable_id (fun _ => Real.exp_pos _)
  have hp := measurableSet_falseReached (fun _ : E × CoarsePreparedResult J ι => L) (fun _ => ell)
    (fun q => prefixF0 prior s q.1) (fun q => prefixF1 prior s h q.1)
    (fun q => Tests.exactMixedTimeJeffreys prior s q.1 (Real.exp (3*h))) (fun q => q.2.1)
    measurable_const measurable_const (hF0.comp measurable_fst) (hF1.comp measurable_fst)
    (hD.comp measurable_fst) measurable_snd.fst
  have ha := (measurable_coarseRoundsFalse hJ prior s h L).comp
    (measurable_fst.prodMk (show Measurable (fun q : E × CoarsePreparedResult J ι => q.2.2.2.2.2) from
      measurable_snd.snd.snd.snd.snd))
  exact (hp.union ha.setOf).mem

end SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.Algorithm
open MeasureTheory Execution
attribute [local instance] sigmaDiscrete sumDiscrete
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]
local notation "E" => ExactControllerValue data
local notation "F" => ExactFinePredictorAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "D" => DispatchAttempt schedule shift hx0 hx1
local notation "FP" => E × FineStored schedule.common.J (Fin data.d)
local notation "CP" => CoarsePreparedResult schedule.common.J (Fin data.d)
local notation "R" => DispatchFullRecord schedule shift hx0 hx1

/-- Fine execution has no posterior test. A coarse error is determined by the actual stored data. -/
def dispatchAttemptFalse (z : E) : D → Prop
  | .fine .. => False
  | .coarse a out =>
      let cell := exactCoarsePrefixCell schedule shift hx0 hx1 a
      CoarseFalseReached prior cell.left cell.length z (schedule.tolerance cell.length) schedule.common.L2⁻¹ out

def dispatchAttemptCoarse : D → ℕ
  | .fine .. => 0
  | .coarse .. => 1

/-- One per bad attempt, not one per bad local test. Rejected attempts remain present. -/
def dispatchFalseCount (z : E) (rs : List D) : ℕ := by
  classical
  exact (rs.map (fun a => if dispatchAttemptFalse schedule shift hx0 hx1 prior z a then 1 else 0)).sum

def dispatchCoarseCount (rs : List D) : ℕ :=
  (rs.map (dispatchAttemptCoarse schedule shift hx0 hx1)).sum

/-- Input recovery uses the actual boundary memory already in the full record. -/
def dispatchRecordFalseCount (r : R) : ℕ :=
  dispatchFalseCount schedule shift hx0 hx1 prior (dispatchRecordInitialValue schedule shift hx0 hx1 r) r.1.2

theorem measurable_dispatchAttemptFalse :
    Measurable (fun q : E × D => dispatchAttemptFalse schedule shift hx0 hx1 prior q.1 q.2) := by
  let f : C × (E × CP) → Prop := fun q =>
    let cell := exactCoarsePrefixCell schedule shift hx0 hx1 q.1
    CoarseFalseReached prior cell.left cell.length q.2.1 (schedule.tolerance cell.length) schedule.common.L2⁻¹ q.2.2
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro a
    let cell := exactCoarsePrefixCell schedule shift hx0 hx1 a
    simpa only [f, cell] using measurable_coarseFalseReached schedule.common.two_le_J prior
      cell.left cell.length (schedule.tolerance cell.length) schedule.common.L2⁻¹
  have hc : Measurable (fun q : E × (C × CP) => f (q.2.1, (q.1, q.2.2))) :=
    hf.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  have hs : Measurable (Sum.elim (fun _ : E × (F × FP) => False)
      (fun q : E × (C × CP) => f (q.2.1, (q.1, q.2.2)))) := measurable_const.sumElim hc
  have he := hs.comp (MeasurableEquiv.prodSumDistrib E (F × FP) (C × CP)).measurable
  convert he.comp (measurable_fst.prodMk
    ((dispatchAttemptMeasurableEquiv schedule shift hx0 hx1).measurable.comp measurable_snd)) using 1
  funext q
  rcases q with ⟨z, a⟩
  cases a <;> rfl

theorem measurable_dispatchAttemptCoarse : Measurable (dispatchAttemptCoarse schedule shift hx0 hx1) := by
  have hm : Measurable (Sum.elim (fun _ : F × FP => (0 : ℕ)) (fun _ : C × CP => (1 : ℕ))) :=
    measurable_const.sumElim measurable_const
  convert hm.comp (dispatchAttemptMeasurableEquiv schedule shift hx0 hx1).measurable using 1
  funext a
  cases a <;> rfl

theorem measurable_dispatchFalseCount :
    Measurable (fun q : E × List D => dispatchFalseCount schedule shift hx0 hx1 prior q.1 q.2) := by
  classical
  exact measurable_finiteList_param_sum _
    (measurable_const.ite (measurable_dispatchAttemptFalse schedule shift hx0 hx1 prior).setOf measurable_const)

theorem measurable_dispatchCoarseCount : Measurable (dispatchCoarseCount schedule shift hx0 hx1) := by
  unfold dispatchCoarseCount
  have hm := measurable_finiteList_param_sum
    (fun q : Unit × D => dispatchAttemptCoarse schedule shift hx0 hx1 q.2)
    ((measurable_dispatchAttemptCoarse schedule shift hx0 hx1).comp measurable_snd)
  simpa only [Function.comp_def, id_eq] using hm.comp
    ((measurable_const (a := ())).prodMk (measurable_id : Measurable (id : List D → List D)))

theorem measurable_dispatchRecordFalseCount : Measurable (dispatchRecordFalseCount schedule shift hx0 hx1 prior) := by
  unfold dispatchRecordFalseCount
  have hi : Measurable (fun r : R => (dispatchRecordInitialValue schedule shift hx0 hx1 r, r.1.2)) :=
    (measurable_dispatchRecordInitialValue schedule shift hx0 hx1).prodMk (measurable_snd.comp measurable_fst)
  simpa only [Function.comp_def] using
    (measurable_dispatchFalseCount schedule shift hx0 hx1 prior).comp hi

end SqrtDiffusion.Algorithm
