import SqrtDiffusion.Algorithm.Execution.ExactDispatchExecution
import SqrtDiffusion.Algorithm.Execution.CoarseSeedLaw

/-! # Full product/sum measurable structures on actual dispatch records -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory Execution ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "F" => ExactFinePredictorAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "E" => ExactControllerValue data
local notation "FP" => E × FineStored schedule.common.J (Fin data.d)
local notation "CP" => CoarsePreparedResult schedule.common.J (Fin data.d)

abbrev DispatchMemoryData := ℝ × E × ℝ × List P × List P × List C

def dispatchMemoryEquiv : M ≃ DispatchMemoryData schedule shift hx0 hx1 where
  toFun d := (d.time, d.value, d.reserved, d.requested, d.accepted, d.rejected)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv d := by cases d; rfl
  right_inv p := rfl

instance dispatchMemorySpace : MeasurableSpace M :=
  MeasurableSpace.comap (dispatchMemoryEquiv schedule shift hx0 hx1) inferInstance

def dispatchMemoryMeasurableEquiv : M ≃ᵐ DispatchMemoryData schedule shift hx0 hx1 where
  toEquiv := dispatchMemoryEquiv schedule shift hx0 hx1
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    apply measurable_comap_iff.2
    exact measurable_id

abbrev DispatchAttemptData := (F × FP) ⊕ (C × CP)

def dispatchAttemptEquiv : DispatchAttempt schedule shift hx0 hx1 ≃
    DispatchAttemptData schedule shift hx0 hx1 where
  toFun
    | .fine a out => .inl (a, out)
    | .coarse a out => .inr (a, out)
  invFun
    | .inl (a, out) => .fine a out
    | .inr (a, out) => .coarse a out
  left_inv r := by cases r <;> rfl
  right_inv r := by cases r <;> rfl

instance dispatchAttemptSpace : MeasurableSpace (DispatchAttempt schedule shift hx0 hx1) :=
  MeasurableSpace.comap (dispatchAttemptEquiv schedule shift hx0 hx1) inferInstance

def dispatchAttemptMeasurableEquiv : DispatchAttempt schedule shift hx0 hx1 ≃ᵐ
    DispatchAttemptData schedule shift hx0 hx1 where
  toEquiv := dispatchAttemptEquiv schedule shift hx0 hx1
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    apply measurable_comap_iff.2
    exact measurable_id

abbrev DispatchBoundaryData := M ⊕ (P × List P × M) ⊕ (F × List P × M × FP) ⊕ (C × List P × M × CP)

def dispatchBoundaryEquiv : DispatchBoundary schedule shift hx0 hx1 ≃
    DispatchBoundaryData schedule shift hx0 hx1 where
  toFun
    | .completed d => .inl d
    | .exhausted a vs d => .inr (.inl (a, vs, d))
    | .fine a vs d out => .inr (.inr (.inl (a, vs, d, out)))
    | .coarse a vs d out => .inr (.inr (.inr (a, vs, d, out)))
  invFun
    | .inl d => .completed d
    | .inr (.inl (a, vs, d)) => .exhausted a vs d
    | .inr (.inr (.inl (a, vs, d, out))) => .fine a vs d out
    | .inr (.inr (.inr (a, vs, d, out))) => .coarse a vs d out
  left_inv r := by cases r <;> rfl
  right_inv r := by rcases r with r | r | r | r <;> rfl

instance dispatchBoundarySpace : MeasurableSpace (DispatchBoundary schedule shift hx0 hx1) :=
  MeasurableSpace.comap (dispatchBoundaryEquiv schedule shift hx0 hx1) inferInstance

def dispatchBoundaryMeasurableEquiv : DispatchBoundary schedule shift hx0 hx1 ≃ᵐ
    DispatchBoundaryData schedule shift hx0 hx1 where
  toEquiv := dispatchBoundaryEquiv schedule shift hx0 hx1
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    apply measurable_comap_iff.2
    exact measurable_id

abbrev DispatchFullRecord := DispatchResult schedule shift hx0 hx1 × List (ScoreEvent (Fin data.d))

variable {α : Type*} [MeasurableSpace α]
variable {schedule shift hx0 hx1}

theorem measurable_dispatchMemory {d : α → M}
    (ht : Measurable (fun a => (d a).time)) (hv : Measurable (fun a => (d a).value))
    (hr : Measurable (fun a => (d a).reserved)) (hq : Measurable (fun a => (d a).requested))
    (ha : Measurable (fun a => (d a).accepted)) (hj : Measurable (fun a => (d a).rejected)) : Measurable d := by
  apply measurable_comap_iff.2
  exact ht.prodMk (hv.prodMk (hr.prodMk (hq.prodMk (ha.prodMk hj))))

theorem measurable_dispatchMemory_time : Measurable (fun d : M => d.time) :=
  (comap_measurable (dispatchMemoryEquiv schedule shift hx0 hx1)).fst

theorem measurable_dispatchMemory_value : Measurable (fun d : M => d.value) :=
  (comap_measurable (dispatchMemoryEquiv schedule shift hx0 hx1)).snd.fst

theorem measurable_dispatchMemory_reserved : Measurable (fun d : M => d.reserved) :=
  (comap_measurable (dispatchMemoryEquiv schedule shift hx0 hx1)).snd.snd.fst

theorem measurable_dispatchMemory_requested : Measurable (fun d : M => d.requested) :=
  (comap_measurable (dispatchMemoryEquiv schedule shift hx0 hx1)).snd.snd.snd.fst

theorem measurable_dispatchMemory_accepted : Measurable (fun d : M => d.accepted) :=
  (comap_measurable (dispatchMemoryEquiv schedule shift hx0 hx1)).snd.snd.snd.snd.fst

theorem measurable_dispatchMemory_rejected : Measurable (fun d : M => d.rejected) :=
  (comap_measurable (dispatchMemoryEquiv schedule shift hx0 hx1)).snd.snd.snd.snd.snd

theorem measurable_dispatchMemory_reserve (v : P) (A : ℝ) :
    Measurable (fun d : M => d.reserve v A) := by
  apply measurable_dispatchMemory
  · exact measurable_dispatchMemory_time
  · exact measurable_dispatchMemory_value
  · exact measurable_dispatchMemory_reserved.add_const A
  · exact measurable_finiteList_append measurable_dispatchMemory_requested measurable_const
  · exact measurable_dispatchMemory_accepted
  · exact measurable_dispatchMemory_rejected

theorem measurable_dispatchMemory_reject (a : C) : Measurable (fun d : M => d.reject a) := by
  apply measurable_dispatchMemory
  · exact measurable_dispatchMemory_time
  · exact measurable_dispatchMemory_value
  · exact measurable_dispatchMemory_reserved
  · exact measurable_dispatchMemory_requested
  · exact measurable_dispatchMemory_accepted
  · exact measurable_finiteList_append measurable_dispatchMemory_rejected measurable_const

theorem measurable_dispatchAttempt_fine {a : α → F} {out : α → FP}
    (ha : Measurable a) (ho : Measurable out) :
    Measurable (fun x => DispatchAttempt.fine (a x) (out x)) := by
  apply measurable_comap_iff.2
  exact measurable_inl.comp (ha.prodMk ho)

theorem measurable_dispatchAttempt_coarse {a : α → C} {out : α → CP}
    (ha : Measurable a) (ho : Measurable out) :
    Measurable (fun x => DispatchAttempt.coarse (a x) (out x)) := by
  apply measurable_comap_iff.2
  exact measurable_inr.comp (ha.prodMk ho)

theorem measurable_dispatchBoundary_completed {d : α → M} (hd : Measurable d) :
    Measurable (fun x => DispatchBoundary.completed (d x)) := by
  apply measurable_comap_iff.2
  exact measurable_inl.comp hd

theorem measurable_dispatchBoundary_exhausted {a : α → P} {vs : α → List P} {d : α → M}
    (ha : Measurable a) (hv : Measurable vs) (hd : Measurable d) :
    Measurable (fun x => DispatchBoundary.exhausted (a x) (vs x) (d x)) := by
  apply measurable_comap_iff.2
  exact measurable_inr.comp (measurable_inl.comp (ha.prodMk (hv.prodMk hd)))

theorem measurable_dispatchBoundary_fine {a : α → F} {vs : α → List P} {d : α → M} {out : α → FP}
    (ha : Measurable a) (hv : Measurable vs) (hd : Measurable d) (ho : Measurable out) :
    Measurable (fun x => DispatchBoundary.fine (a x) (vs x) (d x) (out x)) := by
  apply measurable_comap_iff.2
  exact measurable_inr.comp (measurable_inr.comp (measurable_inl.comp (ha.prodMk (hv.prodMk (hd.prodMk ho)))))

theorem measurable_dispatchBoundary_coarse {a : α → C} {vs : α → List P} {d : α → M} {out : α → CP}
    (ha : Measurable a) (hv : Measurable vs) (hd : Measurable d) (ho : Measurable out) :
    Measurable (fun x => DispatchBoundary.coarse (a x) (vs x) (d x) (out x)) := by
  apply measurable_comap_iff.2
  exact measurable_inr.comp (measurable_inr.comp (measurable_inr.comp (ha.prodMk (hv.prodMk (hd.prodMk ho)))))

theorem measurable_dispatchBoundary_memory :
    Measurable (fun r : DispatchBoundary schedule shift hx0 hx1 => r.state.memory) := by
  let f : DispatchBoundaryData schedule shift hx0 hx1 → M :=
    Sum.elim id (Sum.elim (fun q => q.2.2) (Sum.elim (fun q => q.2.2.1) (fun q => q.2.2.1)))
  have h : Measurable f := measurable_id.sumElim
    (measurable_snd.snd.sumElim (measurable_snd.snd.fst.sumElim measurable_snd.snd.fst))
  convert h.comp (dispatchBoundaryMeasurableEquiv schedule shift hx0 hx1).measurable using 1
  funext r
  cases r <;> rfl

end SqrtDiffusion.Algorithm
