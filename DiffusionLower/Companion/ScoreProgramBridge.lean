import DiffusionLower.Model.Basic
import DiffusionLower.Model.Measurability
import SqrtDiffusion.Algorithm.Execution.ScoreProgram

/-!
# Finite score programs as algorithms in the lower-bound oracle model

The program family is selected from the private seed before the oracle is supplied.
Replay consumes only the supplied raw replies. Measurability is required of the
actual replay selectors on every finite raw prefix; arbitrary `ScoreProgram`
continuations are not automatically measurable. This module does not construct
the adaptive upper sampler or discharge its replay-measurability obligations.

Reuse: the existing `Algorithm` transcript, first-halt and query-count semantics
are unchanged. `Backup.ScoreMachineProgram` is a specialized CCDR schedule, not
a generic compiler; no applicable generic compiler was found in the pinned
project or Mathlib control/computability modules.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open SqrtDiffusion.Algorithm.Execution

namespace DiffusionLower.Companion.ScoreProgramBridge

variable {d : ℕ}
abbrev Program (d : ℕ) := ScoreProgram (Fin d) (Euc d)

/-- One supplied raw answer advances one instruction; completed programs absorb it. -/
def consume : Program d → Euc d → Program d
  | .done x, _ => .done x
  | .call _ next, raw => next raw

/-- Physical query selected by the residual instruction. The default is inactive. -/
def nextQuery : Program d → Query d
  | .done _ => (1, 0)
  | .call q _ => (q.variance, q.physicalPoint)

def finished : Program d → Bool
  | .done _ => true
  | .call _ _ => false

/-- Output selected only when the residual instruction has completed. -/
def returned : Program d → Euc d
  | .done x => x
  | .call _ _ => 0

/-- Replay an arbitrary finite raw prefix, without consulting any oracle. -/
def resume (p : Program d) : (n : ℕ) → (Fin n → Euc d) → Program d
  | 0, _ => p
  | n + 1, raw => consume (resume p n (Fin.init raw)) (raw (Fin.last n))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Literal prefix-selector measurability, not an execution-law hypothesis. -/
structure PrefixMeasurable (p : Ω → Program d) : Prop where
  query : ∀ n, Measurable (fun a : Ω × (Fin n → Euc d) => nextQuery (resume (p a.1) n a.2))
  stop : ∀ n, Measurable (fun a : Ω × (Fin n → Euc d) => finished (resume (p a.1) n a.2))
  out : ∀ n, Measurable (fun a : Ω × (Fin n → Euc d) => returned (resume (p a.1) n a.2))

/-- The program compiler reads only private randomness and preceding raw answers. -/
def algorithm (p : Ω → Program d) (hp : PrefixMeasurable p) :
    Algorithm Ω (Query d) (Euc d) (Euc d) where
  query n ω raw := nextQuery (resume (p ω) n raw)
  stop n ω raw := finished (resume (p ω) n raw)
  out n ω raw := returned (resume (p ω) n raw)
  measurable_query := hp.query
  measurable_stop := hp.stop
  measurable_out := hp.out

/-- Only this interpreter step consults the physical score field. -/
def oracleStep (score : Field d) (p : Program d) : Program d :=
  consume p (Field.onQueries score (nextQuery p))

def state (score : Field d) (p : Program d) (n : ℕ) : Program d :=
  (oracleStep score)^[n] p

theorem state_zero (score : Field d) (p : Program d) : state score p 0 = p := rfl

theorem state_succ (score : Field d) (p : Program d) (n : ℕ) :
    state score p (n + 1) = oracleStep score (state score p n) :=
  Function.iterate_succ_apply' _ _ _

theorem state_succ_first (score : Field d) (p : Program d) (n : ℕ) :
    state score p (n + 1) = state score (oracleStep score p) n :=
  Function.iterate_succ_apply _ _ _

/-- The compiled transcript gives exactly the residual program after its raw replies. -/
theorem resume_transcript (p : Ω → Program d) (hp : PrefixMeasurable p)
    (score : Field d) (ω : Ω) (n : ℕ) :
    resume (p ω) n ((algorithm p hp).transcript (Field.onQueries score) ω n) = state score (p ω) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Algorithm.transcript_succ]
    simp only [resume, Fin.init_snoc, Fin.snoc_last]
    rw [ih, state_succ]
    change consume _ (Field.onQueries score (nextQuery (resume (p ω) n _))) = _
    rw [ih]
    rfl

/-- Structural termination and the exact first completed instruction. -/
theorem state_run (score : Field d) (p : Program d) :
    state score p (ScoreProgram.run score p).2.length = .done (ScoreProgram.run score p).1 ∧
      ∀ n < (ScoreProgram.run score p).2.length, finished (state score p n) = false := by
  induction p with
  | done x =>
    simp [ScoreProgram.run, state]
  | call q next ih =>
    have hr := ih (score q.variance q.physicalPoint)
    constructor
    · simpa only [ScoreProgram.run, List.length_cons, state_succ_first, oracleStep,
        nextQuery, Field.onQueries, consume] using hr.1
    · intro n hn
      cases n with
      | zero => rfl
      | succ n =>
        simp only [ScoreProgram.run, List.length_cons, Nat.succ_lt_succ_iff] at hn
        simpa only [state_succ_first, oracleStep, nextQuery, Field.onQueries, consume] using hr.2 n hn

theorem stopped_eq (p : Ω → Program d) (hp : PrefixMeasurable p)
    (score : Field d) (ω : Ω) (n : ℕ) :
    (algorithm p hp).stopped (Field.onQueries score) ω n = finished (state score (p ω) n) := by
  change finished (resume (p ω) n _) = _
  rw [resume_transcript]

/-- Every selected seed terminates, for every field, with no measurability premise on the field. -/
theorem halts (p : Ω → Program d) (hp : PrefixMeasurable p) (score : Field d) (ω : Ω) :
    (algorithm p hp).Halts (Field.onQueries score) ω := by
  refine ⟨(ScoreProgram.run score (p ω)).2.length, ?_⟩
  rw [stopped_eq, (state_run score (p ω)).1]
  rfl

/-- The first halt is the number of actual physical calls, including rejected skeleton calls. -/
theorem haltTime_eq (p : Ω → Program d) (hp : PrefixMeasurable p) (score : Field d) (ω : Ω) :
    (algorithm p hp).haltTime (Field.onQueries score) ω = (ScoreProgram.run score (p ω)).2.length := by
  have ht := halts p hp score ω
  have he : (algorithm p hp).haltTime (Field.onQueries score) ω = Nat.find ht := by
    simp [Algorithm.haltTime, ht]
  rw [he]
  apply le_antisymm
  · apply Nat.find_le
    rw [stopped_eq, (state_run score (p ω)).1]
    rfl
  · by_contra h
    have hlt : Nat.find ht < (ScoreProgram.run score (p ω)).2.length := Nat.lt_of_not_ge h
    have hf := (state_run score (p ω)).2 _ hlt
    have hs := Nat.find_spec ht
    rw [stopped_eq, hf] at hs
    cases hs

/-- The output is exactly the original finite interpreter's output. -/
theorem result_eq (p : Ω → Program d) (hp : PrefixMeasurable p) (score : Field d) (ω : Ω) :
    (algorithm p hp).result (Field.onQueries score) ω = (ScoreProgram.run score (p ω)).1 := by
  unfold Algorithm.result
  change returned (resume (p ω) _ _) = _
  rw [resume_transcript, haltTime_eq, (state_run score (p ω)).1]
  rfl

/-- The lower-bound model counts precisely the same raw score instructions. -/
theorem queryCount_eq (p : Ω → Program d) (hp : PrefixMeasurable p) (score : Field d) (ω : Ω) :
    (algorithm p hp).queryCount (Field.onQueries score) ω =
      ((ScoreProgram.run score (p ω)).2.length : ℝ≥0∞) := by
  rw [(algorithm p hp).queryCount_eq_haltTime (halts p hp score ω), haltTime_eq]

theorem result_law (p : Ω → Program d) (hp : PrefixMeasurable p) (score : Field d) (μ : Measure Ω) :
    μ.map ((algorithm p hp).result (Field.onQueries score)) =
      μ.map (fun ω => (ScoreProgram.run score (p ω)).1) := by
  congr 1
  funext ω
  exact result_eq p hp score ω

theorem expected_count (p : Ω → Program d) (hp : PrefixMeasurable p) (score : Field d) (μ : Measure Ω) :
    (∫⁻ ω, (algorithm p hp).queryCount (Field.onQueries score) ω ∂μ) =
      ∫⁻ ω, ((ScoreProgram.run score (p ω)).2.length : ℝ≥0∞) ∂μ := by
  apply lintegral_congr
  intro ω
  exact queryCount_eq p hp score ω

end DiffusionLower.Companion.ScoreProgramBridge
