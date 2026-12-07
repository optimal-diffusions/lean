import SqrtDiffusion.Algorithm.Execution.DispatchRecordMeasurable

/-! # Joint measurability of the literal complete dispatch interpreter -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm
open MeasureTheory Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "F" => ExactFinePredictorAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "E" => ExactControllerValue data
local notation "S" => DispatchSeedTape schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "T" => List (ScoreEvent (Fin data.d))
local notation "FP" => E × FineStored schedule.common.J (Fin data.d)
local notation "CP" => CoarsePreparedResult schedule.common.J (Fin data.d)
local notation "A" => schedule.common.localAllowance

def dispatchFineRecord (a : F) (vs : List P) (d : M) (out : FP × T) : R :=
  ((.fine a vs (d.reserve a.val A) out.1, [.fine a out.1]), out.2)

def dispatchCoarseReadyRecord (a : C) (vs : List P) (d : M) (out : CP × T) : R :=
  ((.coarse a vs (d.reserve ((g).coarseInclusion a) A) out.1, [.coarse a out.1]), out.2)

def dispatchPrependRecord (a : C) (out : CP × T) (next : R) : R :=
  (DispatchResult.prepend (.coarse a out.1) next.1, out.2 ++ next.2)

variable {α : Type*} [MeasurableSpace α]
variable {schedule shift hx0 hx1}

theorem measurable_dispatchFineRecord (a : F) (vs : List P) {d : α → M} {out : α → FP × T}
    (hd : Measurable d) (ho : Measurable out) :
    Measurable (fun x => dispatchFineRecord schedule shift hx0 hx1 a vs (d x) (out x)) := by
  exact ((measurable_dispatchBoundary_fine measurable_const measurable_const
    ((measurable_dispatchMemory_reserve a.val A).comp hd) ho.fst).prodMk
      (measurable_finiteList_cons (measurable_dispatchAttempt_fine measurable_const ho.fst)
        measurable_const)).prodMk ho.snd

theorem measurable_dispatchCoarseReadyRecord (a : C) (vs : List P) {d : α → M} {out : α → CP × T}
    (hd : Measurable d) (ho : Measurable out) :
    Measurable (fun x => dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs (d x) (out x)) := by
  exact ((measurable_dispatchBoundary_coarse measurable_const measurable_const
    ((measurable_dispatchMemory_reserve ((g).coarseInclusion a) A).comp hd) ho.fst).prodMk
      (measurable_finiteList_cons (measurable_dispatchAttempt_coarse measurable_const ho.fst)
        measurable_const)).prodMk ho.snd

theorem measurable_dispatchPrependRecord (a : C) {out : α → CP × T} {next : α → R}
    (ho : Measurable out) (hn : Measurable next) :
    Measurable (fun x => dispatchPrependRecord schedule shift hx0 hx1 a (out x) (next x)) := by
  exact (hn.fst.fst.prodMk (measurable_finiteList_cons
    (measurable_dispatchAttempt_coarse measurable_const ho.fst) hn.fst.snd)).prodMk
      (measurable_finiteList_append ho.snd hn.snd)

end SqrtDiffusion.Algorithm
namespace SqrtDiffusion.Algorithm
open MeasureTheory Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (hscore : Measurable (Function.uncurry score))
include hscore
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "F" => ExactFinePredictorAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "E" => ExactControllerValue data
local notation "S" => DispatchSeedTape schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "T" => List (ScoreEvent (Fin data.d))
local notation "A" => schedule.common.localAllowance

theorem measurable_dispatchLocalCoarse (a : C) :
    Measurable (fun q : M × S => run score
      (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar a q.1.value
        (q.2 a).1.1 (q.2 a).1.2 (fun i j => (q.2 a).2 (i,j)))) := by
  have hi : Measurable (fun q : M × S => (q.1.value, q.2 a)) :=
    ((measurable_dispatchMemory_value (schedule := schedule) (shift := shift)
      (hx0 := hx0) (hx1 := hx1)).comp measurable_fst).prodMk
        ((measurable_pi_apply a).comp measurable_snd)
  simpa only [Function.comp_def] using
    (measurable_exactCoarsePrecorrector schedule shift hx0 hx1 Cstar a score hscore).comp hi

/-- No callback or independent continuation measurability is assumed. -/
theorem measurable_dispatchRun (pending : List P) :
    Measurable (fun q : M × S => run score
      (dispatchProgram schedule shift hx0 hx1 Cstar N q.2 pending q.1)) := by
  classical
  generalize he : (g).frontierWeight pending = k
  induction k using Nat.strong_induction_on generalizing pending with
  | h k ih =>
    classical
    cases pending with
    | nil =>
      simpa only [dispatchProgram, run] using
        ((measurable_dispatchBoundary_completed measurable_fst).prodMk measurable_const).prodMk
          (measurable_const (a := ([] : T)))
    | cons v vs =>
      have hbudget : MeasurableSet {q : M × S | (N : ℝ) < q.1.reserved + A} :=
        measurableSet_lt measurable_const ((measurable_dispatchMemory_reserved.comp measurable_fst).add_const A)
      have hrefuse : Measurable (fun q : M × S => (((DispatchBoundary.exhausted v vs q.1, []), []) : R)) :=
        ((measurable_dispatchBoundary_exhausted measurable_const measurable_const measurable_fst).prodMk
          measurable_const).prodMk measurable_const
      by_cases hc : schedule.hF < ((g).intervalView v).length
      · let a := (g).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc
        have hincl : (g).coarseInclusion a = v := testedCoarse_inclusion _ _ _ _ _
        have hlt := (g).frontierWeight_reject_lt a vs
        rw [hincl, he] at hlt
        let out (q : M × S) := run score (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar a q.1.value
          (q.2 a).1.1 (q.2 a).1.2 (fun i j => (q.2 a).2 (i,j)))
        have ho : Measurable out := measurable_dispatchLocalCoarse schedule shift hx0 hx1 Cstar score hscore a
        let next (q : M × S) := run score (dispatchProgram schedule shift hx0 hx1 Cstar N q.2
          ((g).coarseLeft a :: (g).coarseRight a :: vs) ((q.1.reserve v A).reject a))
        have hn : Measurable next := by
          simpa only [Function.comp_def] using (ih _ hlt _ rfl).comp
            ((((measurable_dispatchMemory_reject a).comp (measurable_dispatchMemory_reserve v A)).comp
              measurable_fst).prodMk measurable_snd)
        have hready := measurable_dispatchCoarseReadyRecord a vs measurable_fst ho
        have hfail := measurable_dispatchPrependRecord a ho hn
        have hflag : MeasurableSet {q : M × S | (out q).1.2.2.1 = true} :=
          (ho.fst.snd.snd.fst.eq_const true).setOf
        have hm : Measurable (fun q : M × S =>
            if (N : ℝ) < q.1.reserved + A then (((.exhausted v vs q.1, []), []) : R)
            else if (out q).1.2.2.1 = true then dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs q.1 (out q)
            else dispatchPrependRecord schedule shift hx0 hx1 a (out q) (next q)) :=
          hrefuse.ite hbudget (hready.ite hflag hfail)
        convert hm using 1
        funext q
        rw [dispatchProgram]
        by_cases hb : (N : ℝ) < q.1.reserved + A
        · simp only [hb, ite_true, run]
        · simp only [hb, ite_false, hc, dite_true, run_bind]
          split <;> simp only [run, run_map, List.append_nil, dispatchCoarseReadyRecord,
            dispatchPrependRecord, hincl, out, next, a]
      · let a : F := ⟨v, le_of_not_gt hc⟩
        let out (q : M × S) := run score (exactFinePredictorProgram schedule shift hx0 hx1 a q.1.value)
        have ho : Measurable out := (measurable_exactFinePredictor schedule shift hx0 hx1 a score hscore).comp
          (measurable_dispatchMemory_value.comp measurable_fst)
        have hm : Measurable (fun q : M × S =>
            if (N : ℝ) < q.1.reserved + A then (((.exhausted v vs q.1, []), []) : R)
            else dispatchFineRecord schedule shift hx0 hx1 a vs q.1 (out q)) :=
          hrefuse.ite hbudget (measurable_dispatchFineRecord a vs measurable_fst ho)
        convert hm using 1
        funext q
        rw [dispatchProgram]
        by_cases hb : (N : ℝ) < q.1.reserved + A
        · simp only [hb, ite_true, run]
        · simp only [hb, ite_false, hc, dite_false, run_map, dispatchFineRecord, out, a]

theorem measurable_initialDispatchRun :
    Measurable (fun q : E × S => run score
      (initialDispatchProgram schedule shift hx0 hx1 Cstar N q.2 q.1)) := by
  have hm : Measurable (fun z : E => (exactControllerInitial schedule shift hx0 hx1 z).memory) :=
    measurable_dispatchMemory measurable_const measurable_id measurable_const measurable_const
      measurable_const measurable_const
  exact (measurable_dispatchRun schedule shift hx0 hx1 Cstar N score hscore
    (exactControllerInitial schedule shift hx0 hx1 (0 : E)).pending).comp
      ((hm.comp measurable_fst).prodMk measurable_snd)

end SqrtDiffusion.Algorithm
