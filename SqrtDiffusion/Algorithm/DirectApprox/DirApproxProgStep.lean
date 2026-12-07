import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgAux

/-! # The whole coarse local step with approximate scores, up to the reverse SDE step (direct mesh)

`dirApproxCoarseProgram` is Algorithm `alg:approximate-coarse-step` of the latest `main_upper_v2` without
its last line (the reverse SDE step), in the manuscript's order, returning (immediately) as soon as a test
rejects:

1. the covariance component of the second moment test at `(s, z)`;
2. the cache `m̂_s^cache` = the first positive probe of that test (no evaluation);
3. the second moment test at `(u₊, Z^E(u₊))`;
4. the mixed-time Jeffreys test;
5. for `k = 0, …, K_Pic - 1`: the Picard update on the direct dyadic mesh (all distinct nodal estimates, fresh
   draws in every round), then the `2 J²` auxiliary points in order, each with its second moment test;
6. residual validation of `Z^P = Z^{[K_Pic]}` at the `J_val` nodes of each panel.

The result is the record of the executed stages; on acceptance it contains the stored predictor
(`Execution.CoarseStored`, whose curve is `Execution.coarseStoredEval`) and the cache.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### The loop of Picard rounds -/

/-- One Picard round: its nodal data and the block of its auxiliary tests. -/
abbrev DirApproxRoundRecord (P : DirApproxParams) (ι : Type u) [Fintype ι] :=
  CoarseArray P.J ι × (Bool × List (DirApproxAuxRecord P.Jcov P.J ι))

/-- Completed, the stored candidate, and the reached rounds. -/
abbrev DirApproxLoopResult (P : DirApproxParams) (ι : Type u) [Fintype ι] :=
  Bool × CoarseStored P.J ι × List (DirApproxRoundRecord P ι)

section Loop
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
  (sd : DirApproxCoarseSeeds P ι)

/-- The rounds `k₀, k₀ + 1, …, k₀ + n - 1`, each followed by its auxiliary block; the loop stops at the first
block with a rejection, after storing that round's update. -/
def dirApproxLoopProgram : (n k₀ : ℕ) → CoarseStored P.J ι →
    ScoreProgram ι (DirApproxLoopResult P ι)
  | 0, _, previous => .done (true, previous, [])
  | n + 1, k₀, previous =>
    (dirApproxRoundDataProgram hJ s h z m P.a previous (sd.rounds k₀)).bind fun d =>
      (dirApproxAuxBlockProgram P hJ s h z m d (sd.auxCov k₀)).bind fun block =>
        if block.1 then
          (dirApproxLoopProgram n (k₀ + 1) (some d)).map fun tail =>
            (tail.1, tail.2.1, (d, block) :: tail.2.2)
        else .done (false, some d, [(d, block)])

/-- The evaluations of one round: the Picard update and all `2 J²` auxiliary tests. -/
def dirApproxFullRoundCount (P : DirApproxParams) : ℕ :=
  dirApproxRoundCount P.J + 2 * P.J ^ 2 * (1 + 2 * P.Jcov)

/-- The number of score evaluations of a reached round. -/
def dirApproxRoundRecordCount (r : DirApproxRoundRecord P ι) : ℕ :=
  dirApproxRoundCount P.J + r.2.2.length * (1 + 2 * P.Jcov)

theorem dirApproxLoopProgram_atMost (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    CallsAtMost (n * dirApproxFullRoundCount P) (dirApproxLoopProgram P hJ s h z m sd n k₀ previous) := by
  induction n generalizing k₀ previous with
  | zero => exact .done _ _
  | succ n ih =>
    have hr := dirApproxRoundDataProgram_exactCalls hJ s h z m P.a previous (sd.rounds k₀)
    have hnext (d : CoarseArray P.J ι) :
        CallsAtMost ((2 * P.J ^ 2) * (1 + 2 * P.Jcov) + n * dirApproxFullRoundCount P)
          ((dirApproxAuxBlockProgram P hJ s h z m d (sd.auxCov k₀)).bind fun block =>
            if block.1 then
              (dirApproxLoopProgram P hJ s h z m sd n (k₀ + 1) (some d)).map fun tail =>
                (tail.1, tail.2.1, (d, block) :: tail.2.2)
            else .done (false, some d, [(d, block)])) := by
      refine CallsAtMost.bind (dirApproxAuxBlockProgram_atMost P hJ s h z m d _) _ ?_
      intro block
      split
      · exact (ih (k₀ + 1) (some d)).map _
      · exact .done _ _
    have := CallsAtMost.bind hr.atMost _ hnext
    unfold dirApproxLoopProgram
    convert this using 1
    unfold dirApproxFullRoundCount
    ring

/-- A completed loop's evaluations are the sum of the counts of its reached rounds; it reaches at most `n`
rounds, and exactly `n` if it passed. -/
theorem dirApproxLoopProgram_replies_length (n k₀ : ℕ) (previous : CoarseStored P.J ι)
    {r : DirApproxLoopResult P ι} {t : List (ScoreEvent ι)}
    (hr : Replies (dirApproxLoopProgram P hJ s h z m sd n k₀ previous) r t) :
    t.length = (r.2.2.map (dirApproxRoundRecordCount P)).sum ∧ r.2.2.length ≤ n ∧
      (r.1 = true → r.2.2.length = n) := by
  induction n generalizing k₀ previous r t with
  | zero =>
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp
  | succ n ih =>
    unfold dirApproxLoopProgram at hr
    obtain ⟨d, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
    have hl0 := (dirApproxRoundDataProgram_exactCalls hJ s h z m P.a previous
      (sd.rounds k₀)).replies_length h₀
    obtain ⟨block, t₂, t₃, h₂, h₃, rfl⟩ := (replies_bind_iff _ _ _ _).mp h₁
    have hl2 := (dirApproxAuxBlockProgram_replies_count P hJ s h z m d _ h₂).1
    by_cases hb : block.1 = true
    · simp only [hb, ite_true] at h₃
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp h₃
      obtain ⟨c1, c2, c3⟩ := ih (k₀ + 1) (some d) ht
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, hl0, hl2, c1, List.map_cons, List.sum_cons,
          dirApproxRoundRecordCount]
        ring
      · simp only [List.length_cons]; omega
      · intro hh
        simp only [List.length_cons]
        have := c3 hh
        omega
    · simp only [hb] at h₃
      obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp h₃
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, hl0, hl2, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, dirApproxRoundRecordCount, List.append_nil, add_zero]
      · simp
      · intro hh; exact absurd hh (by simp)

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the loop. -/
def dirApproxLoopPotential : (n k₀ : ℕ) → CoarseStored P.J ι → DirApproxLoopResult P ι
  | 0, _, previous => (true, previous, [])
  | n + 1, k₀, previous =>
    let d := dirApproxRoundData hJ s h z m P.a score previous (sd.rounds k₀)
    let block := dirApproxAuxBlockPotential P hJ s h z m d score (sd.auxCov k₀)
    if block.1 then
      let tail := dirApproxLoopPotential n (k₀ + 1) (some d)
      (tail.1, tail.2.1, (d, block) :: tail.2.2)
    else (false, some d, [(d, block)])

/-- The raw events of the reached rounds: round events, then the reached auxiliary tests. -/
def dirApproxLoopEvents : (n k₀ : ℕ) → CoarseStored P.J ι → List (ScoreEvent ι)
  | 0, _, _ => []
  | n + 1, k₀, previous =>
    let d := dirApproxRoundData hJ s h z m P.a score previous (sd.rounds k₀)
    let block := dirApproxAuxBlockPotential P hJ s h z m d score (sd.auxCov k₀)
    dirApproxRoundEvents hJ s h z m P.a score previous (sd.rounds k₀) ++
      (dirApproxAuxBlockEvents P hJ s h z m d score (sd.auxCov k₀) ++
        if block.1 then dirApproxLoopEvents n (k₀ + 1) (some d) else [])

theorem run_dirApproxLoopProgram (ha : 0 < P.a) (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    run score (dirApproxLoopProgram P hJ s h z m sd n k₀ previous) =
      (dirApproxLoopPotential P hJ s h z m sd score n k₀ previous,
        dirApproxLoopEvents P hJ s h z m sd score n k₀ previous) := by
  induction n generalizing k₀ previous with
  | zero => rfl
  | succ n ih =>
    simp only [dirApproxLoopProgram, run_bind, run_dirApproxRoundDataProgram hJ s h z m P.a score,
      run_dirApproxAuxBlockProgram P hJ s h z m _ score ha]
    by_cases hb : (dirApproxAuxBlockPotential P hJ s h z m
        (dirApproxRoundData hJ s h z m P.a score previous (sd.rounds k₀)) score (sd.auxCov k₀)).1 = true
    · simp only [hb, ite_true, run_map, ih]
      simp [dirApproxLoopPotential, dirApproxLoopEvents, hb]
    · simp [dirApproxLoopPotential, dirApproxLoopEvents, hb, ScoreProgram.run]

theorem dirApproxLoopEvents_length (ha : 0 < P.a) (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    (dirApproxLoopEvents P hJ s h z m sd score n k₀ previous).length =
      ((dirApproxLoopPotential P hJ s h z m sd score n k₀ previous).2.2.map
        (dirApproxRoundRecordCount P)).sum := by
  have hr := run_replies score (dirApproxLoopProgram P hJ s h z m sd n k₀ previous)
  rw [run_dirApproxLoopProgram P hJ s h z m sd score ha] at hr
  exact (dirApproxLoopProgram_replies_length P hJ s h z m sd n k₀ previous hr).1

theorem dirApproxLoopPotential_rounds (ha : 0 < P.a) (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    (dirApproxLoopPotential P hJ s h z m sd score n k₀ previous).2.2.length ≤ n ∧
      ((dirApproxLoopPotential P hJ s h z m sd score n k₀ previous).1 = true →
        (dirApproxLoopPotential P hJ s h z m sd score n k₀ previous).2.2.length = n) := by
  have hr := run_replies score (dirApproxLoopProgram P hJ s h z m sd n k₀ previous)
  rw [run_dirApproxLoopProgram P hJ s h z m sd score ha] at hr
  exact (dirApproxLoopProgram_replies_length P hJ s h z m sd n k₀ previous hr).2

/-- **The stored curve of the loop is the recurrence at the number of reached rounds**: after a rejection the
latest update is stored (and its tests failed); after a pass, `n` rounds. -/
theorem dirApproxLoopPotential_stored (n : ℕ) :
    (dirApproxLoopPotential P hJ s h z m sd score n 0 none).2.1 =
      dirApproxCoarseStoredRecurrence hJ s h z m P.a score sd.rounds
        (dirApproxLoopPotential P hJ s h z m sd score n 0 none).2.2.length := by
  -- general statement from round `k₀` with the recurrence's tail
  have key : ∀ (n k₀ : ℕ) (previous : CoarseStored P.J ι),
      previous = dirApproxCoarseStoredRecurrence hJ s h z m P.a score sd.rounds k₀ →
      (dirApproxLoopPotential P hJ s h z m sd score n k₀ previous).2.1 =
        dirApproxCoarseStoredRecurrence hJ s h z m P.a score sd.rounds
          (k₀ + (dirApproxLoopPotential P hJ s h z m sd score n k₀ previous).2.2.length) := by
    intro n
    induction n with
    | zero => intro k₀ previous hp; simpa [dirApproxLoopPotential] using hp
    | succ n ih =>
      intro k₀ previous hp
      subst hp
      simp only [dirApproxLoopPotential]
      split_ifs with hb
      · have := ih (k₀ + 1) (some (dirApproxRoundData hJ s h z m P.a score
          (dirApproxCoarseStoredRecurrence hJ s h z m P.a score sd.rounds k₀) (sd.rounds k₀))) rfl
        simp only [List.length_cons]
        rw [this]
        congr 1
        omega
      · simp [dirApproxCoarseStoredRecurrence]
  simpa using key n 0 none rfl

end Loop

/-! ### The coarse step -/

/-- The record of one coarse local step.  `accepted` is true exactly when every test accepted; the stored
curve is meaningful (the predictor) when it is. -/
structure DirApproxCoarseResult (P : DirApproxParams) (ι : Type u) [Fintype ι] where
  prefixResult : DirApproxPrefixResult P.Jcov ι
  rounds : List (DirApproxRoundRecord P ι)
  stored : CoarseStored P.J ι
  loopPassed : Bool
  residual : Option (ApproxResidualRecord P.J P.Nval ι)
  accepted : Bool

section Step
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι)

/-- **Algorithm `approximate-coarse-step`, without the reverse SDE step.** -/
def dirApproxCoarseProgram : ScoreProgram ι (DirApproxCoarseResult P ι) :=
  (dirApproxPrefixProgram P s h z sd).bind fun pr =>
    match pr with
    | .ready c0 _ _ =>
      (dirApproxLoopProgram P hJ s h z (dirApproxFirstProbe c0.run) sd P.K 0 none).bind fun loop =>
        if loop.1 then
          (dirApproxResidualProgram hJ hNv s h z (dirApproxFirstProbe c0.run) loop.2.1 P.a
              sd.residual).map
            fun res => ⟨pr, loop.2.2, loop.2.1, true, some res, approxAccepts res.statistic P.κres P.ε⟩
        else .done ⟨pr, loop.2.2, loop.2.1, false, none, false⟩
    | _ => .done ⟨pr, [], none, false, none, false⟩

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted coarse step. -/
def dirApproxCoarsePotential : DirApproxCoarseResult P ι :=
  match dirApproxPrefixPotential P s h z sd score with
  | .ready c0 c1 mix =>
    let loop := dirApproxLoopPotential P hJ s h z (dirApproxFirstProbe c0.run) sd score P.K 0 none
    if loop.1 then
      let res := dirApproxResidualPotentialRecord hJ hNv s h z (dirApproxFirstProbe c0.run) loop.2.1
        P.a score sd.residual
      ⟨.ready c0 c1 mix, loop.2.2, loop.2.1, true, some res, approxAccepts res.statistic P.κres P.ε⟩
    else ⟨.ready c0 c1 mix, loop.2.2, loop.2.1, false, none, false⟩
  | pr => ⟨pr, [], none, false, none, false⟩

/-- The raw events of the interpreted coarse step: the prefix, then only the reached rounds, then the residual
test if every round passed. -/
def dirApproxCoarseEvents : List (ScoreEvent ι) :=
  dirApproxPrefixEvents P s h z sd score ++
    match dirApproxPrefixPotential P s h z sd score with
    | .ready c0 _ _ =>
      let loop := dirApproxLoopPotential P hJ s h z (dirApproxFirstProbe c0.run) sd score P.K 0 none
      dirApproxLoopEvents P hJ s h z (dirApproxFirstProbe c0.run) sd score P.K 0 none ++
        if loop.1 then
          dirApproxResidualEvents hJ hNv s h z (dirApproxFirstProbe c0.run) loop.2.1 P.a score
            sd.residual
        else []
    | _ => []

/-- **Interpreted coarse local step.**  The result and the full raw trace are the proof denotations, which
read the draws of a stage only when it is reached. -/
theorem run_dirApproxCoarseProgram (ha : 0 < P.a) :
    run score (dirApproxCoarseProgram P hJ hNv s h z sd) =
      (dirApproxCoarsePotential P hJ hNv s h z sd score,
        dirApproxCoarseEvents P hJ hNv s h z sd score) := by
  unfold dirApproxCoarseProgram
  rw [run_bind, run_dirApproxPrefixProgram P s h z sd score ha]
  unfold dirApproxCoarsePotential dirApproxCoarseEvents
  generalize dirApproxPrefixPotential P s h z sd score = pr
  cases pr with
  | startRejected c0 => rfl
  | eulerRejected c0 c1 => rfl
  | mixedRejected c0 c1 mix => rfl
  | ready c0 c1 mix =>
    have hrun := run_dirApproxLoopProgram P hJ s h z (dirApproxFirstProbe c0.run) sd score ha P.K 0 none
    simp only [run_bind, hrun]
    by_cases hl : (dirApproxLoopPotential P hJ s h z (dirApproxFirstProbe c0.run) sd score P.K 0
        none).1 = true
    · simp only [hl, ite_true, run_map, run_dirApproxResidualProgram]
    · simp only [hl]
      simp [ScoreProgram.run]

/-! ### Counts -/

/-- The prescribed allowance of one coarse local step before the reverse SDE step: the prefix
`6 + 4 J_cov`, `K_Pic` rounds of `2 (J (J - 1) + 1) + 2 J² (1 + 2 J_cov)` evaluations (the Picard update and
all auxiliary tests), and the `2 (J N_val + 1)` validation estimates. -/
def dirApproxCoarseAllowance (P : DirApproxParams) : ℕ :=
  ((1 + 2 * P.Jcov) + ((1 + 2 * P.Jcov) + 4)) + P.K * dirApproxFullRoundCount P +
    2 * (P.J * P.Nval + 1)

/-- **Allowance of the coarse step**: on every raw-reply path, at most `dirApproxCoarseAllowance P` score
evaluations occur. -/
theorem dirApproxCoarseProgram_atMost :
    CallsAtMost (dirApproxCoarseAllowance P) (dirApproxCoarseProgram P hJ hNv s h z sd) := by
  unfold dirApproxCoarseProgram dirApproxCoarseAllowance
  rw [show ((1 + 2 * P.Jcov) + ((1 + 2 * P.Jcov) + 4)) + P.K * dirApproxFullRoundCount P +
      2 * (P.J * P.Nval + 1) = ((1 + 2 * P.Jcov) + ((1 + 2 * P.Jcov) + 4)) +
      (P.K * dirApproxFullRoundCount P + 2 * (P.J * P.Nval + 1)) by ring]
  refine CallsAtMost.bind (dirApproxPrefixProgram_atMost P s h z sd) _ fun pr => ?_
  cases pr with
  | startRejected c0 => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | eulerRejected c0 c1 => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | mixedRejected c0 c1 mix => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | ready c0 c1 mix =>
    refine CallsAtMost.bind (dirApproxLoopProgram_atMost P hJ s h z (dirApproxFirstProbe c0.run) sd
      P.K 0 none) _ fun loop => ?_
    split
    · have hres := dirApproxResidualProgram_exactCalls hJ hNv s h z (dirApproxFirstProbe c0.run)
        loop.2.1 P.a (by omega) sd.residual
      exact (hres.map _).atMost
    · exact (CallsAtMost.done _ _).mono (Nat.zero_le _)

/-- The number of score evaluations of the stages recorded in a result. -/
def DirApproxCoarseResult.count {P : DirApproxParams} (r : DirApproxCoarseResult P ι) : ℕ :=
  r.prefixResult.count P.Jcov + (r.rounds.map (dirApproxRoundRecordCount P)).sum +
    (if r.residual.isSome then 2 * (P.J * P.Nval + 1) else 0)

/-- **Exact evaluation count of the interpreted coarse step, including early rejection**: the number of
raw events is the sum of the counts of the stages that were reached (prefix stages, reached rounds with their
reached auxiliary tests, and the residual test only if every round passed). -/
theorem dirApproxCoarseEvents_length (ha : 0 < P.a) :
    (dirApproxCoarseEvents P hJ hNv s h z sd score).length =
      (dirApproxCoarsePotential P hJ hNv s h z sd score).count := by
  have hp := dirApproxPrefixEvents_length P s h z sd score ha
  unfold dirApproxCoarseEvents dirApproxCoarsePotential
  generalize dirApproxPrefixPotential P s h z sd score = pr at hp
  cases pr with
  | startRejected c0 => simpa [DirApproxCoarseResult.count] using hp
  | eulerRejected c0 c1 => simpa [DirApproxCoarseResult.count] using hp
  | mixedRejected c0 c1 mix => simpa [DirApproxCoarseResult.count] using hp
  | ready c0 c1 mix =>
    have hl := dirApproxLoopEvents_length P hJ s h z (dirApproxFirstProbe c0.run) sd score ha P.K 0
      none
    by_cases hb : (dirApproxLoopPotential P hJ s h z (dirApproxFirstProbe c0.run) sd score P.K 0
        none).1 = true
    · have hres := dirApproxResidualEvents_length hJ hNv s h z (dirApproxFirstProbe c0.run)
        (dirApproxLoopPotential P hJ s h z (dirApproxFirstProbe c0.run) sd score P.K 0 none).2.1
        P.a score (by omega) sd.residual
      simp only [hb, ite_true, List.length_append, hp, hl, DirApproxCoarseResult.count,
        Option.isSome_some, hres]
      simp [DirApproxPrefixResult.count]
      omega
    · simp [hb, List.length_append, hp, hl, DirApproxCoarseResult.count, DirApproxPrefixResult.count]

/-- The stored curve of a coarse step is the recurrence at the number of reached rounds (in particular at
`K_Pic` after acceptance), with the cache `dirApproxFirstProbe` of the starting test. -/
theorem dirApproxCoarsePotential_stored (c0 c1 mix)
    (hpr : dirApproxPrefixPotential P s h z sd score = .ready c0 c1 mix) :
    (dirApproxCoarsePotential P hJ hNv s h z sd score).stored =
      dirApproxCoarseStoredRecurrence hJ s h z (dirApproxFirstProbe c0.run) P.a score sd.rounds
        (dirApproxCoarsePotential P hJ hNv s h z sd score).rounds.length := by
  have hk := dirApproxLoopPotential_stored P hJ s h z (dirApproxFirstProbe c0.run) sd score P.K
  unfold dirApproxCoarsePotential
  rw [hpr]
  dsimp only
  split_ifs <;> exact hk

end Step

end SqrtDiffusion.Algorithm.Execution
