import DiffusionLower.Companion.SeededAdaptiveProgram

/-!
# Deterministic cache consistency for the actual adaptive program

The executable constructor is unchanged and has no prior or field argument.
The field-dependent expressions in this module are proof-side denotations.
The contract was independently reviewed by sec6_upper and released by the
coordinator. No kernel-law, accuracy, or count conclusion is assumed here.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory
open scoped Classical

namespace DiffusionLower.Companion.CachedStateSimulation

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open CachedLocalProgram ObservableControl SeededAdaptiveProgram

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched

/-- The memory relation is checked against exactly the current source record. -/
def StrongMemory (score : ℝ → Pt S → Pt S) (state : State T data sched) : Prop :=
  state.1.exc = false ∧
    (state.1.phase = 2 → Item.valid S state.1.cur ∧
      state.2 = some (cMean T data sched score state.1.cur (state.1.z, state.1.sd),
        cStored T data sched score state.1.cur (state.1.z, state.1.sd)))

theorem initialized_strongMemory (score : ℝ → Pt S → Pt S) (z : Pt S) :
    StrongMemory T data sched score (initRec S z, none) := by
  constructor
  · rfl
  · intro hphase
    change (1 : ℕ) = 2 at hphase
    contradiction

/-- The accepted precursor computes precisely the source cache and predictor
values; the executable subsequently reuses them without another evaluation. -/
theorem accepted_coarse_memory (r : Rec S) (sd : Seeds S) (score : ℝ → Pt S → Pt S)
    (hcoarse : r.cur.1 = 0)
    (hacc : (run score (coarseProg S (Item.toCoarse r.cur) r.z sd)).1.accepted = true) :
    let prepared := (run score (coarseProg S (Item.toCoarse r.cur) r.z sd)).1
    (prepared.prefixResult.cache, prepared.stored) =
      (cMean T data sched score r.cur (r.z, sd), cStored T data sched score r.cur (r.z, sd)) := by
  dsimp only
  have ha := (T.S data sched).prec_pos ((Gr S).mesh (Item.toCoarse r.cur).1)
  have hrun := run_dirApproxV3KLCoarseProgram
    (schedParams S ((Gr S).mesh (Item.toCoarse r.cur).1))
    (schedParams_two_le_J S _) (schedParams_Nval_pos S _)
    ((Gr S).start (Item.toCoarse r.cur)) ((Gr S).mesh (Item.toCoarse r.cur).1) r.z
    (dirApproxV3KLToSeeds (seedAt S sd (Item.toCoarse r.cur))) score ha
  have hpot := hacc
  unfold coarseProg at hpot
  rw [hrun] at hpot
  have hs := coarseStoredK_eq_of_accepted S ((Gr S).mesh (Item.toCoarse r.cur).1)
    score ((Gr S).start (Item.toCoarse r.cur)) (r.z, seedAt S sd (Item.toCoarse r.cur)) hpot
  change (dirApproxV3KLCoarsePotential _ _ _ _ _ _ _ _).stored = _ at hs
  apply Prod.ext
  · unfold coarseProg
    rw [precursor_cache _ _ _ _ _ _ _ score ha]
    simp only [cMean, hcoarse, ↓reduceIte, dirApproxV3Cache]
  · unfold coarseProg
    rw [hrun, hs]
    simp only [cStored, hcoarse, ↓reduceIte]

theorem readyProgram_strongMemory (N : ℕ) (r : Rec S) (sd : Seeds S)
    (score : ℝ → Pt S → Pt S) :
    StrongMemory T data sched score (run score (readyProgram T data sched N r sd)).1 := by
  by_cases hv : Item.valid S r.cur
  · by_cases hb : OutOfBudget S N r.Q
    · simp [StrongMemory, readyProgram, hv, hb, run, readyControl, readyControlG, Rec.phase, Rec.exc, Rec.mk]
    · by_cases hboundary : r.cur.1 = 1
      · have hc0 : r.cur.1 ≠ 0 := by omega
        simp [StrongMemory, readyProgram, hv, hb, hboundary, run_map, run_dirApproxV3CacheProgram,
          readyControl, readyControlG, cMean, cStored, cS,
          Rec.phase, Rec.exc, Rec.cur, Rec.z, Rec.mk]
      · have hc0 : r.cur.1 = 0 := by
          rcases hv with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · contradiction
        by_cases hacc : (run score (coarseProg S (Item.toCoarse r.cur) r.z sd)).1.accepted = true
        · have hm := accepted_coarse_memory T data sched r sd score hc0 hacc
          dsimp only at hm
          simp only [StrongMemory, readyProgram, hv, not_true_eq_false, ite_false, hb, hboundary,
            run_map, hacc, ite_true, readyControl, readyControlG, Rec.phase, Rec.exc, Rec.cur,
            Rec.z, Rec.sd, Rec.mk]
          exact ⟨trivial, fun _ => ⟨trivial, congrArg some hm⟩⟩
        · by_cases hrefine : Item.refinable S r.cur
          all_goals simp [StrongMemory, readyProgram, hv, hb, hboundary, run_map, readyControl,
            readyControlG, hacc, hrefine, Rec.phase, Rec.exc, Rec.mk]
  · simp [StrongMemory, readyProgram, hv, run, readyControl, readyControlG, Rec.phase, Rec.exc, Rec.mk]

/-- The original implementation's deterministic round denotation, on supplied
private seeds. Its exception tests are analytical metadata only. -/
def sourceStep (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (N : ℕ) (r : Rec S) (row : Row T data sched) : Rec S :=
  match r.phase with
  | 1 => readyG S prior score N (readyKey S r) (r.z, row.1)
  | 2 => corrRec S r (run score (corrProg T data sched score r.cur (r.z, r.sd) row.2)).1
  | 3 => haltImpl S r
  | _ => r

theorem sourceStep_eraseException (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (N : ℕ) (r : Rec S) (row : Row T data sched) :
    eraseException S (sourceStep T data sched prior score N (eraseException S r) row) =
      eraseException S (sourceStep T data sched prior score N r row) := by
  match hp : r.phase with
  | 0 =>
    simp only [sourceStep, show (eraseException S r).phase = 0 from hp, hp, eraseException_idem]
  | 1 =>
    simp only [sourceStep, show (eraseException S r).phase = 1 from hp, hp]
    rw [eraseException_readyG, eraseException_readyG, readyControl_eraseException]
    rfl
  | 2 =>
    simp only [sourceStep, show (eraseException S r).phase = 2 from hp, hp]
    rfl
  | 3 =>
    simp only [sourceStep, show (eraseException S r).phase = 3 from hp, hp]
    rfl
  | n + 4 =>
    simp only [sourceStep, show (eraseException S r).phase = n + 4 from hp, hp]
    rfl

theorem eraseException_eq_self (r : Rec S) (h : r.exc = false) : eraseException S r = r := by
  unfold eraseException
  rw [← h]

theorem storedCorrector_eq_wired (r : Rec S) (row : Row T data sched)
    (score : ℝ → Pt S → Pt S) (hv : Item.valid S r.cur) :
    storedCorrectorProgram (T.S data sched).sched.common.two_le_J
      (cS T data sched r.cur) (cH T data sched r.cur)
      (cEta T data sched r.cur) (cR T data sched r.cur) r.z
      (cMean T data sched score r.cur (r.z, r.sd)) (cStored T data sched score r.cur (r.z, r.sd))
      (cM T data sched r.cur) (cK T data sched r.cur) (row.2 r.cur) =
        corrProg T data sched score r.cur (r.z, r.sd) row.2 := by
  rw [corrProg, ite_eq_left hv]
  rfl

/-- The actual step preserves the derived memory relation and simulates the
original deterministic branch functions after exception erasure. -/
theorem step_simulation (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (N : ℕ) (state : State T data sched) (row : Row T data sched)
    (hstate : StrongMemory T data sched score state) :
    StrongMemory T data sched score (run score (stepProgram T data sched N state row)).1 ∧
      (run score (stepProgram T data sched N state row)).1.1 =
        eraseException S (sourceStep T data sched prior score N state.1 row) := by
  have he := eraseException_eq_self T data sched state.1 hstate.1
  match hp : state.1.phase with
  | 0 =>
    simp only [stepProgram, sourceStep, hp, run, he]
    exact ⟨hstate, trivial⟩
  | 1 =>
    simp only [stepProgram, sourceStep, hp]
    exact ⟨readyProgram_strongMemory T data sched N state.1 row.1 score,
      run_ready_record_eq_source T data sched prior N state.1 row.1 score⟩
  | 2 =>
    obtain ⟨hv, hmem⟩ := hstate.2 hp
    rw [run_step_corrector T data sched N state row score _ hp hmem,
      storedCorrector_eq_wired T data sched state.1 row score hv]
    dsimp only
    constructor
    · constructor
      · exact hstate.1
      · intro hphase
        change (if Item.valid S (if Item.valid S state.1.cur then Item.next S state.1.cur else Item.done)
          then 1 else 4) = 2 at hphase
        split_ifs at hphase <;> contradiction
    · simp only [sourceStep, hp, eraseException_corrRec, he]
  | 3 =>
    simp only [stepProgram, sourceStep, hp, run]
    constructor
    · exact ⟨hstate.1, by intro hphase; change (4 : ℕ) = 2 at hphase; contradiction⟩
    · rw [eraseException_haltImpl, he]
  | n + 4 =>
    simp only [stepProgram, sourceStep, hp, run, he]
    exact ⟨hstate, trivial⟩

/-- Proof-side deterministic trajectory; this is not a kernel-law identity. -/
def sourceRounds (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (N : ℕ) (rows : Fin (nMax S) → Row T data sched) :
    (fuel start : ℕ) → start + fuel ≤ nMax S → Rec S → Rec S
  | 0, _, _, r => r
  | fuel + 1, start, hbound, r =>
    sourceRounds prior score N rows fuel (start + 1) (by omega)
      (sourceStep T data sched prior score N r (rows ⟨start, by omega⟩))

/-- Complete finite trajectory simulation, deriving every use of the memory
relation from initialization and the preceding actual executed step. -/
theorem rounds_simulation (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (N : ℕ) (rows : Fin (nMax S) → Row T data sched)
    (fuel start : ℕ) (hbound : start + fuel ≤ nMax S)
    (state : State T data sched) (r : Rec S) (hstate : StrongMemory T data sched score state)
    (hr : state.1 = eraseException S r) :
    StrongMemory T data sched score (run score (roundsProgram T data sched N rows fuel start hbound state)).1 ∧
      (run score (roundsProgram T data sched N rows fuel start hbound state)).1.1 =
        eraseException S (sourceRounds T data sched prior score N rows fuel start hbound r) := by
  induction fuel generalizing start state r with
  | zero => exact ⟨hstate, hr⟩
  | succ fuel ih =>
    rw [run_rounds_succ, sourceRounds]
    obtain ⟨hnext, hrec⟩ := step_simulation T data sched prior score N state (rows ⟨start, by omega⟩) hstate
    rw [hr, sourceStep_eraseException] at hrec
    exact ih _ _ _ _ hnext hrec

theorem initialized_rounds_simulation (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (N : ℕ) (seed : Seed T data sched)
    (fuel : ℕ) (hbound : 1 + fuel ≤ nMax S) :
    (run score (roundsProgram T data sched N seed.2 fuel 1 hbound (initRec S seed.1, none))).1.1 =
      eraseException S (sourceRounds T data sched prior score N seed.2 fuel 1 hbound (initRec S seed.1)) := by
  exact (rounds_simulation T data sched prior score N seed.2 fuel 1 hbound _ _
    (initialized_strongMemory T data sched score seed.1) rfl).2

/-- The same terminal vector, including the actual default-output decision.
This theorem is pointwise and asserts no probability-law equality. -/
theorem adaptive_output_eq_source (prior : Measure (Pt S)) [IsProbabilityMeasure prior]
    (score : ℝ → Pt S → Pt S) (N : ℕ) (seed : Seed T data sched) :
    (run score (adaptiveProgram T data sched N seed)).1 =
      recordOutput S (sourceRounds T data sched prior score N seed.2 (nMax S - 1) 1 (by
        have : 0 < nMax S := by unfold nMax; omega
        omega) (initRec S seed.1)) := by
  rw [run_adaptiveProgram]
  dsimp only
  rw [initialized_rounds_simulation T data sched prior score N seed (nMax S - 1),
    recordOutput_eraseException]

end DiffusionLower.Companion.CachedStateSimulation
