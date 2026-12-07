import SqrtDiffusion.Algorithm.Execution.BoundedScoreExecution
import SqrtDiffusion.Algorithm.NovemberGridPadding

/-! Capping physical score programs. A terminal relay has no query; after a
nonterminal round consumes its full selector-and-corrector trace, only the
remaining live-round budget can be used. The theorem is pathwise for arbitrary
raw answers, not an expected query bound. -/

noncomputable section

namespace SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.Algorithm.Execution
open ScoreProgram

variable {ι V : Type} {N : ℕ}

/-- The seed for a live row is an ordinary program input and generates no raw
score call by itself. The iterator never runs the row program at terminal. -/
def cappedScoreState (row : ℕ → State N V → ScoreProgram ι (State N V)) :
    ℕ → ℕ → State N V → ScoreProgram ι (State N V)
  | 0, _, x => .done x
  | k + 1, j, x =>
    if x.1 = terminal N then .done x
    else (row j x).bind (cappedScoreState row k (j + 1))

/-- A deterministic readout cannot add a charge. For the physical run this
readout multiplies by the terminal scale on success and gives zero on timeout. -/
def cappedScoreResult [Zero V] (scale : V → V)
    (row : ℕ → State N V → ScoreProgram ι (State N V)) (m : ℕ) (x : State N V) :
    ScoreProgram ι V :=
  (cappedScoreState row m 0 x).map
    (fun y => if y.1 = terminal N then scale y.2 else 0)

theorem cappedScoreState_replies_bound
    (row : ℕ → State N V → ScoreProgram ι (State N V)) (Q : ℕ)
    (hrow : ∀ j x, x.1 ≠ terminal N → ∀ y trace, Replies (row j x) y trace → trace.length ≤ Q)
    (m j : ℕ) (x y : State N V) (trace : List (ScoreEvent ι))
    (h : Replies (cappedScoreState row m j x) y trace) :
    trace.length ≤ m * Q := by
  induction m generalizing j x y trace with
  | zero =>
    rw [cappedScoreState] at h
    cases h
    simp
  | succ k ih =>
    rw [cappedScoreState] at h
    split at h
    · cases h
      simp
    · rename_i hLive
      obtain ⟨u, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp h
      rw [List.length_append, Nat.succ_mul, Nat.add_comm (k * Q) Q]
      exact Nat.add_le_add (hrow j x hLive u t₀ h₀) (ih (j + 1) u y t₁ h₁)

theorem cappedScoreResult_replies_bound [Zero V]
    (scale : V → V) (row : ℕ → State N V → ScoreProgram ι (State N V)) (Q : ℕ)
    (hrow : ∀ j x, x.1 ≠ terminal N → ∀ y trace, Replies (row j x) y trace → trace.length ≤ Q)
    (m : ℕ) (x : State N V) (u : V) (trace : List (ScoreEvent ι))
    (h : Replies (cappedScoreResult scale row m x) u trace) :
    trace.length ≤ m * Q := by
  rw [cappedScoreResult, ScoreProgram.map] at h
  obtain ⟨y, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp h
  cases h₁
  simpa using cappedScoreState_replies_bound row Q hrow m 0 x y t₀ h₀

theorem cappedScoreResult_run_length [Zero V]
    (scale : V → V) (row : ℕ → State N V → ScoreProgram ι (State N V))
    (Q : ℕ)
    (hrow : ∀ j x, x.1 ≠ terminal N → ∀ y trace, Replies (row j x) y trace → trace.length ≤ Q)
    (m : ℕ) (x : State N V) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    (ScoreProgram.run score (cappedScoreResult scale row m x)).2.length ≤ m * Q :=
  cappedScoreResult_replies_bound scale row Q hrow m x _ _ (run_replies _ _)

/-- The pure capped relay uses the exact same terminal padding rule, but
forgets the reply trace. This allows the executable loop to be matched to
a proved (law-level) row implementation by pointwise run equality. -/
def cappedStateValue (step : ℕ → State N V → State N V) :
    ℕ → ℕ → State N V → State N V
  | 0, _, x => x
  | k + 1, j, x =>
    if x.1 = terminal N then x
    else cappedStateValue step k (j + 1) (step j x)

theorem cappedScoreState_run_value
    (row : ℕ → State N V → ScoreProgram ι (State N V))
    (step : ℕ → State N V → State N V)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hstep : ∀ j x, x.1 ≠ terminal N → (ScoreProgram.run score (row j x)).1 = step j x)
    (m j : ℕ) (x : State N V) :
    (ScoreProgram.run score (cappedScoreState row m j x)).1 =
      cappedStateValue step m j x := by
  induction m generalizing j x with
  | zero => rfl
  | succ k ih =>
    rw [cappedScoreState, cappedStateValue]
    split
    ·
      simp [ScoreProgram.run]
    · rename_i ht
      simp [run_bind, ih, hstep j x ht]

/-- The selector may return a cached record. Both it and the continuation
must be counted; a reused cache is charged only in the selector program. -/
theorem cappedSelectorVisit_replies_bound {R : Type}
    (prepare : ℕ → State N V → ScoreProgram ι R)
    (advance : ℕ → State N V → R → ScoreProgram ι (State N V))
    (Q₀ Q₁ : ℕ)
    (hprepare : ∀ j x, x.1 ≠ terminal N → ∀ u trace, Replies (prepare j x) u trace → trace.length ≤ Q₀)
    (hadvance : ∀ j x, x.1 ≠ terminal N → ∀ u y trace, Replies (advance j x u) y trace → trace.length ≤ Q₁)
    (m : ℕ) (x y : State N V) (trace : List (ScoreEvent ι))
    (h : Replies (cappedScoreState (fun j x => (prepare j x).bind (advance j x)) m 0 x) y trace) :
    trace.length ≤ m * (Q₀ + Q₁) := by
  refine cappedScoreState_replies_bound _ _ ?_ m 0 x y trace h
  intro j x' hl y' t ht
  obtain ⟨u,t₀,t₁,h₀,h₁,rfl⟩ := (replies_bind_iff _ _ _ _).mp ht
  exact List.length_append.trans_le (Nat.add_le_add (hprepare j x' hl u t₀ h₀) (hadvance j x' hl u y' t₁ h₁))

end SqrtDiffusion.NovemberGridPadding
