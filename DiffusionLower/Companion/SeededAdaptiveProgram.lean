import DiffusionLower.Companion.CachedLocalProgram
import DiffusionLower.Companion.ObservableControl
import SqrtDiffusion.Algorithm.V3SamplerCapCount

/-!
# A finite adaptive score program with retained local data

The constructor uses only public parameters, an initial Gaussian vector, and
fixed finite arrays of private predictor/corrector seeds. No constructor takes
a field or prior. A ready round retains its actual returned cache and predictor
for the following corrector round. The recursion preserves the source phase
chronology, including its idle and default-output rounds.

The proved interpreter identities retain every raw score event. This module
does not yet identify the complete seeded history with the source kernel law
or establish raw-prefix selector measurability. Those are separate obligations
before this program can provide a uniform fast-sampler witness.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory
open scoped Classical

namespace DiffusionLower.Companion.SeededAdaptiveProgram

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.DirectApprox
open CachedLocalProgram ObservableControl

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched

/-- Only values produced by the counted precursor enter the pending memory. -/
abbrev Pending := Pt S × CoarseStored (T.S data sched).J (Fin (T.S data sched).data.d)
abbrev State := Rec S × Option (Pending T data sched)
abbrev Row := Seeds S × CΩ T data sched
abbrev Seed := Pt S × (Fin (nMax S) → Row T data sched)

/-- The public finite product law is chosen before the unknown input. -/
def seedLaw : Measure (Seed T data sched) :=
  (stdGaussian (Pt S)).prod (Measure.pi fun _ : Fin (nMax S) =>
    (V3Sampler.seedLaw S).prod (cν T data sched))

instance : IsProbabilityMeasure (seedLaw T data sched) := by
  unfold seedLaw
  infer_instance

/-- Budget and interval guards precede every score instruction. -/
def readyProgram (N : ℕ) (r : Rec S) (sd : Seeds S) :
    ScoreProgram (Fin (T.S data sched).data.d) (State T data sched) :=
  if ¬ Item.valid S r.cur then .done (readyControl S N r sd false, none)
  else if OutOfBudget S N r.Q then .done (readyControl S N r sd false, none)
  else if r.cur.1 = 1 then
    (dirApproxV3CacheProgram (cS T data sched r.cur) r.z).map fun cache =>
      (readyControl S N r sd true, some (cache, none))
  else
    (coarseProg S (Item.toCoarse r.cur) r.z sd).map fun prepared =>
      (readyControl S N r sd prepared.accepted,
        if prepared.accepted then some (prepared.prefixResult.cache, prepared.stored) else none)

/-- One source round, with the corrector supplied solely from retained memory. -/
def stepProgram (N : ℕ) (state : State T data sched) (row : Row T data sched) :
    ScoreProgram (Fin (T.S data sched).data.d) (State T data sched) :=
  match state.1.phase with
  | 1 => readyProgram T data sched N state.1 row.1
  | 2 =>
    match state.2 with
    | some memory =>
      (storedCorrectorProgram (T.S data sched).sched.common.two_le_J
        (cS T data sched state.1.cur) (cH T data sched state.1.cur)
        (cEta T data sched state.1.cur) (cR T data sched state.1.cur)
        state.1.z memory.1 memory.2 (cM T data sched state.1.cur) (cK T data sched state.1.cur)
        (row.2 state.1.cur)).map fun endpoint => (corrRec S state.1 endpoint, none)
    | none => .done (state.1, none)
  | 3 => .done (haltImpl S state.1, none)
  | _ => .done state

/-- Finite forward chronology. The bound makes every selected row an original
array coordinate; no row is selected twice. -/
def roundsProgram (N : ℕ) (rows : Fin (nMax S) → Row T data sched) :
    (fuel start : ℕ) → start + fuel ≤ nMax S → State T data sched →
      ScoreProgram (Fin (T.S data sched).data.d) (State T data sched)
  | 0, _, _, state => .done state
  | fuel + 1, start, hbound, state =>
    (stepProgram T data sched N state (rows ⟨start, by omega⟩)).bind fun next =>
      roundsProgram N rows fuel (start + 1) (by omega) next

/-- The complete capped adaptive program, with the original terminal output. -/
def adaptiveProgram (N : ℕ) (seed : Seed T data sched) : ScoreProgram (Fin (T.S data sched).data.d) (Pt S) :=
  (roundsProgram T data sched N seed.2 (nMax S - 1) 1 (by
    have : 0 < nMax S := by unfold nMax; omega
    omega) (initRec S seed.1, none)).map fun last => recordOutput S last.1

theorem run_step_ready (N : ℕ) (state : State T data sched) (row : Row T data sched)
    (score : ℝ → Pt S → Pt S) (hphase : state.1.phase = 1) :
    run score (stepProgram T data sched N state row) =
      run score (readyProgram T data sched N state.1 row.1) := by
  simp only [stepProgram, hphase]

/-- In particular, the stored values cannot trigger an uncounted cache lookup. -/
theorem run_step_corrector (N : ℕ) (state : State T data sched) (row : Row T data sched)
    (score : ℝ → Pt S → Pt S) (memory : Pending T data sched)
    (hphase : state.1.phase = 2) (hmem : state.2 = some memory) :
    run score (stepProgram T data sched N state row) =
      let correction := run score (storedCorrectorProgram (T.S data sched).sched.common.two_le_J
        (cS T data sched state.1.cur) (cH T data sched state.1.cur)
        (cEta T data sched state.1.cur) (cR T data sched state.1.cur)
        state.1.z memory.1 memory.2 (cM T data sched state.1.cur) (cK T data sched state.1.cur)
        (row.2 state.1.cur))
      ((corrRec S state.1 correction.1, none), correction.2) := by
  simp only [stepProgram, hphase, hmem, run_map]

/-- Exact complete trace concatenation of consecutive source rounds. -/
theorem run_rounds_succ (N : ℕ) (rows : Fin (nMax S) → Row T data sched)
    (fuel start : ℕ) (hbound : start + (fuel + 1) ≤ nMax S) (state : State T data sched)
    (score : ℝ → Pt S → Pt S) :
    run score (roundsProgram T data sched N rows (fuel + 1) start hbound state) =
      let first := run score (stepProgram T data sched N state (rows ⟨start, by omega⟩))
      let rest := run score (roundsProgram T data sched N rows fuel (start + 1) (by omega) first.1)
      (rest.1, first.2 ++ rest.2) := by
  rw [roundsProgram, run_bind]

/-- The terminal output and trace belong to this one finite program. -/
theorem run_adaptiveProgram (N : ℕ) (seed : Seed T data sched) (score : ℝ → Pt S → Pt S) :
    run score (adaptiveProgram T data sched N seed) =
      let final := run score (roundsProgram T data sched N seed.2 (nMax S - 1) 1 (by
        have : 0 < nMax S := by unfold nMax; omega
        omega) (initRec S seed.1, none))
      (recordOutput S final.1.1, final.2) := by
  rw [adaptiveProgram, run_map]

/-- The ready control is exactly the executed precursor's acceptance decision. -/
theorem run_ready_record (N : ℕ) (r : Rec S) (sd : Seeds S) (score : ℝ → Pt S → Pt S) :
    (run score (readyProgram T data sched N r sd)).1.1 =
      readyControl S N r sd (accDec S score (Item.toCoarse r.cur) r.z sd) := by
  unfold readyProgram
  by_cases hv : Item.valid S r.cur
  · by_cases hb : OutOfBudget S N r.Q
    · simp [hv, hb, run, readyControl, readyControlG]
    · by_cases hboundary : r.cur.1 = 1
      · simp [hv, hb, hboundary, run_map, readyControl, readyControlG]
      · simp only [hv, not_true_eq_false, ite_false, hb, hboundary, run_map]
        rw [← accDec_eq_run]
  · simp [hv, run, readyControl, readyControlG]

/-- Analysis-only exception tests do not enter the executable ready program. -/
theorem run_ready_record_eq_source (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (N : ℕ) (r : Rec S) (sd : Seeds S) (score : ℝ → Pt S → Pt S) :
    (run score (readyProgram T data sched N r sd)).1.1 =
      eraseException S (readyG S prior score N (readyKey S r) (r.z, sd)) := by
  rw [run_ready_record, eraseException_readyG]

/-- Readiness for a corrector always comes with data returned by its precursor. -/
def HasPending (state : State T data sched) : Prop :=
  state.1.phase = 2 → ∃ memory, state.2 = some memory

theorem readyProgram_hasPending (N : ℕ) (r : Rec S) (sd : Seeds S)
    (score : ℝ → Pt S → Pt S) :
    HasPending T data sched (run score (readyProgram T data sched N r sd)).1 := by
  intro hphase
  by_cases hv : Item.valid S r.cur
  · by_cases hb : OutOfBudget S N r.Q
    · simp [readyProgram, hv, hb, run, readyControl, readyControlG] at hphase
    · by_cases hboundary : r.cur.1 = 1
      · simp only [readyProgram, hv, not_true_eq_false, ite_false, hb, hboundary, ite_true, run_map]
        exact ⟨_, rfl⟩
      · by_cases hacc : (run score (coarseProg S (Item.toCoarse r.cur) r.z sd)).1.accepted = true
        · simp only [readyProgram, hv, not_true_eq_false, ite_false, hb, hboundary, run_map]
          exact ⟨_, ite_eq_left hacc⟩
        · by_cases hrefine : Item.refinable S r.cur
          all_goals simp [readyProgram, hv, hb, hboundary, run_map, readyControl, readyControlG,
            hacc, hrefine, Rec.phase, Rec.mk] at hphase
  · simp [readyProgram, hv, run, readyControl, readyControlG] at hphase

/-- The missing-memory branch is excluded on any state satisfying the invariant. -/
theorem pending_exists_of_corrector (state : State T data sched)
    (hstate : HasPending T data sched state) (hphase : state.1.phase = 2) :
    ∃ memory, state.2 = some memory := hstate hphase

theorem stepProgram_hasPending (N : ℕ) (state : State T data sched) (row : Row T data sched)
    (score : ℝ → Pt S → Pt S) (hstate : HasPending T data sched state) :
    HasPending T data sched (run score (stepProgram T data sched N state row)).1 := by
  match hp : state.1.phase with
  | 0 => simpa only [stepProgram, hp, run] using hstate
  | 1 => simpa only [stepProgram, hp] using readyProgram_hasPending T data sched N state.1 row.1 score
  | 2 =>
    obtain ⟨memory, hmem⟩ := hstate hp
    intro hphase
    simp only [stepProgram, hp, hmem, run_map] at hphase
    change (if Item.valid S (if Item.valid S state.1.cur then Item.next S state.1.cur else Item.done)
      then 1 else 4) = 2 at hphase
    split_ifs at hphase <;> contradiction
  | 3 =>
    intro hphase
    simp [stepProgram, hp, run, haltImpl, Rec.phase, Rec.mk] at hphase
  | n + 4 => simpa only [stepProgram, hp, run] using hstate

/-- The invariant holds after every finite prefix of the actual adaptive run. -/
theorem roundsProgram_hasPending (N : ℕ) (rows : Fin (nMax S) → Row T data sched)
    (score : ℝ → Pt S → Pt S) (fuel start : ℕ) (hbound : start + fuel ≤ nMax S)
    (state : State T data sched) (hstate : HasPending T data sched state) :
    HasPending T data sched (run score (roundsProgram T data sched N rows fuel start hbound state)).1 := by
  induction fuel generalizing start state with
  | zero => exact hstate
  | succ fuel ih =>
    rw [run_rounds_succ]
    exact ih _ _ _ (stepProgram_hasPending T data sched N state _ score hstate)

theorem initialized_prefix_hasPending (N : ℕ) (seed : Seed T data sched)
    (score : ℝ → Pt S → Pt S) (fuel : ℕ) (hbound : 1 + fuel ≤ nMax S) :
    HasPending T data sched (run score (roundsProgram T data sched N seed.2 fuel 1 hbound
      (initRec S seed.1, none))).1 := by
  apply roundsProgram_hasPending
  intro hphase
  change (1 : ℕ) = 2 at hphase
  contradiction

end DiffusionLower.Companion.SeededAdaptiveProgram
