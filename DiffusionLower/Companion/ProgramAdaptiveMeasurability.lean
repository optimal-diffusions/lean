import DiffusionLower.Companion.ProgramAdaptiveLocalMeasurability

/-! # Complete adaptive measurability on every arbitrary raw-reply prefix

All phases, including corrector-without-memory and idle phases, are handled.
The finite round recursion consumes actual returned states. No reached-state,
field, law, accuracy or successful-test premise is used.
Exact global contract independently reviewed by sec6_branch_audit and
released by coordinator root.
-/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024
open MeasureTheory
open scoped Classical
namespace DiffusionLower.Companion.ProgramMeasurability
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Algorithm.V3ClaimAWire SqrtDiffusion.Algorithm.DirectApprox
open CachedLocalProgram ObservableControl SeededAdaptiveProgram

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched

/-- A total memory view: its default is used only by the separate none branch. -/
def correctorAt (c : Item) (state : State T data sched) (row : Row T data sched) :
    ScoreProgram (Fin (T.S data sched).data.d) (State T data sched) :=
  let memory := state.2.getD (0, none)
  (storedCorrectorProgram (T.S data sched).sched.common.two_le_J
    (cS T data sched c) (cH T data sched c) (cEta T data sched c) (cR T data sched c)
    state.1.z memory.1 memory.2 (cM T data sched c) (cK T data sched c) (row.2 c)).map
    fun endpoint => (corrRec S state.1 endpoint, none)

theorem correctorAt_family (c : Item) :
    FamilyMeasurable (fun w : State T data sched × Row T data sched =>
      correctorAt T data sched c w.1 w.2) (zeroState T data sched) := by
  have hmemory := pending_value T data sched
    (measurable_fst.snd : Measurable (fun w : State T data sched × Row T data sched => w.1.2))
  have hp := adaptiveCorrector T data sched c
    ((measurable_recz S).comp measurable_fst.fst) hmemory.fst hmemory.snd
    (measurable_snd.snd : Measurable (fun w : State T data sched × Row T data sched => w.2.2))
  exact map _ _ 0 (zeroState T data sched) hp
    (((measurable_corrRec S).comp (measurable_fst.fst.fst.prodMk measurable_snd)).prodMk measurable_const)

def correctorWithMemory (state : State T data sched) (row : Row T data sched) :
    ScoreProgram (Fin (T.S data sched).data.d) (State T data sched) :=
  if state.2.isSome then correctorAt T data sched state.1.cur state row
  else .done (state.1, none)

theorem correctorWithMemory_family :
    FamilyMeasurable (fun w : State T data sched × Row T data sched =>
      correctorWithMemory T data sched w.1 w.2) (zeroState T data sched) := by
  have hsome := select (fun c (w : State T data sched × Row T data sched) =>
      correctorAt T data sched c w.1 w.2) _ (correctorAt_family T data sched)
    (fun w => w.1.1.cur) ((measurable_cur S).comp measurable_fst.fst)
  have hnone : FamilyMeasurable (d := (T.S data sched).data.d)
      (fun w : State T data sched × Row T data sched => ScoreProgram.done
        (w.1.1, (none : Option (Pending T data sched)))) (zeroState T data sched) :=
    done _ (measurable_fst.fst.prodMk measurable_const)
  simpa only [correctorWithMemory, Set.mem_preimage, Set.mem_singleton_iff] using
    ite (zeroState T data sched)
    ((pending_isSome T data sched (measurable_fst.snd :
      Measurable (fun w : State T data sched × Row T data sched => w.1.2)))
      (measurableSet_singleton true)) hsome hnone

def phaseAt (N phase : ℕ) (state : State T data sched) (row : Row T data sched) :
    ScoreProgram (Fin (T.S data sched).data.d) (State T data sched) :=
  if phase = 1 then readyProgram T data sched N state.1 row.1
  else if phase = 2 then correctorWithMemory T data sched state row
  else if phase = 3 then .done (haltImpl S state.1, none)
  else .done state

theorem phaseAt_family (N phase : ℕ) :
    FamilyMeasurable (fun w : State T data sched × Row T data sched =>
      phaseAt T data sched N phase w.1 w.2) (zeroState T data sched) := by
  unfold phaseAt
  by_cases h1 : phase = 1
  · simp only [ite_eq_left h1]
    exact (ready T data sched N).precomp (measurable_fst.fst.prodMk measurable_snd.fst)
  · simp only [ite_eq_right h1]
    by_cases h2 : phase = 2
    · simp only [ite_eq_left h2]
      exact correctorWithMemory_family T data sched
    · simp only [ite_eq_right h2]
      by_cases h3 : phase = 3
      · simp only [ite_eq_left h3]
        exact done _ (((measurable_haltImpl S).comp measurable_fst.fst).prodMk measurable_const)
      · simp only [ite_eq_right h3]
        exact done _ measurable_fst

theorem step (N : ℕ) :
    FamilyMeasurable (fun w : State T data sched × Row T data sched =>
      stepProgram T data sched N w.1 w.2) (zeroState T data sched) := by
  have hp := select (fun phase (w : State T data sched × Row T data sched) =>
      phaseAt T data sched N phase w.1 w.2) _ (phaseAt_family T data sched N)
    (fun w => w.1.1.phase) ((measurable_phase S).comp measurable_fst.fst)
  convert hp using 1
  funext w
  unfold phaseAt stepProgram
  match he : w.1.1.phase with
  | 0 => simp only [Nat.reduceEqDiff, ite_false]
  | 1 => simp only [ite_true]
  | 2 =>
    simp only [Nat.reduceEqDiff, ite_false, ite_true, correctorWithMemory]
    cases hm : w.1.2 <;> simp only [hm, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      ite_false, ite_true, correctorAt, Option.getD_some]
  | 3 => simp only [Nat.reduceEqDiff, ite_false, ite_true]
  | n + 4 => simp only [ite_false,
      show n + 4 ≠ 1 by omega, show n + 4 ≠ 2 by omega, show n + 4 ≠ 3 by omega]

theorem rounds (N fuel start : ℕ) (hbound : start + fuel ≤ nMax S) :
    FamilyMeasurable (fun w : (Fin (nMax S) → Row T data sched) × State T data sched =>
      roundsProgram T data sched N w.1 fuel start hbound w.2) (zeroState T data sched) := by
  induction fuel generalizing start with
  | zero => exact done _ measurable_snd
  | succ fuel ih =>
    have hhead := (step T data sched N).precomp
      (f := fun w : (Fin (nMax S) → Row T data sched) × State T data sched =>
        (w.2, w.1 ⟨start, by omega⟩))
      (measurable_snd.prodMk ((measurable_pi_apply (⟨start, by omega⟩ : Fin (nMax S))).comp measurable_fst))
    have htail := (ih (start + 1) (by omega)).precomp
      (f := fun w : ((Fin (nMax S) → Row T data sched) × State T data sched) × State T data sched =>
        (w.1.1, w.2)) (measurable_fst.fst.prodMk measurable_snd)
    exact bind _ _ (zeroState T data sched) (zeroState T data sched) hhead htail

/-- All local suppliers, control phases and finite feedback continuations are
discharged for the one actual finite program and its original full seed. -/
theorem adaptive (N : ℕ) : FamilyMeasurable (adaptiveProgram T data sched N) 0 := by
  have hp := (rounds T data sched N (nMax S - 1) 1 (by
      have : 0 < nMax S := by unfold nMax; omega
      omega)).precomp
    (f := fun seed : Seed T data sched => (seed.2, (initRec S seed.1, none)))
    (measurable_snd.prodMk (((measurable_initRec S).comp measurable_fst).prodMk measurable_const))
  have hout : Measurable (fun w : Seed T data sched × State T data sched => recordOutput S w.2.1) :=
    Measurable.ite ((show Measurable (fun w : Seed T data sched × State T data sched => w.2.1.dflt) from by fun_prop)
      (measurableSet_singleton true)) measurable_const
      (((measurable_recz S).comp measurable_snd.fst).const_smul (Real.sqrt (T.S data sched).data.delta))
  exact map _ _ (zeroState T data sched) 0 hp hout

end DiffusionLower.Companion.ProgramMeasurability
