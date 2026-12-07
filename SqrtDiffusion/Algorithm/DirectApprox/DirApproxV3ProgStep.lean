import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgStage

/-! # `main_upper_v3`: the whole coarse local step (before the reverse SDE step), counts, decisions, accepted run

`dirApproxV3CoarseProgram` is Algorithm `alg:approximate-coarse-step` of `main_upper_v3` (`f4882dc`) without its last line (the
reverse SDE step), in the manuscript's order, returning (immediately) as soon as a test rejects:

1. the raw cache `m̂_s^cache = m̂_s(z)` (one evaluation);
2. the starting covariance component `Ŝ_cov`, probes centred at the cache;
3. the second moment test at `(u₊, Z^E(u₊))`, then the mixed-time test;
4. for `k = 0, …, K_Pic - 1`: the Picard update (one forward estimate per distinct node, centred at the rescaled cache), then the
   `2 J²` auxiliary points in order, each with its second moment test;
5. residual validation of `Z^P = Z^{[K_Pic]}`.

The exact count of a step that passed all tests is `dirApproxV3CoarseAllowance P`
`= 1 + 4 J_cov + 4 + K_Pic (J (J - 1) + 1 + 4 J² J_cov) + (J N_val + 1)`.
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
abbrev DirApproxV3RoundRecord (P : DirApproxParams) (ι : Type u) [Fintype ι] :=
  CoarseArray P.J ι × (Bool × List (DirApproxV3AuxRecord P.Jcov P.J ι))

/-- Completed, the stored candidate, and the reached rounds. -/
abbrev DirApproxV3LoopResult (P : DirApproxParams) (ι : Type u) [Fintype ι] :=
  Bool × CoarseStored P.J ι × List (DirApproxV3RoundRecord P ι)

section Loop
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
  (sd : DirApproxV3Seeds P ι)

/-- The rounds `k₀, k₀ + 1, …, k₀ + n - 1`, each followed by its auxiliary block; the loop stops at the first
block with a rejection, after storing that round's update. -/
def dirApproxV3LoopProgram : (n k₀ : ℕ) → CoarseStored P.J ι →
    ScoreProgram ι (DirApproxV3LoopResult P ι)
  | 0, _, previous => .done (true, previous, [])
  | n + 1, k₀, previous =>
    (dirApproxV3RoundDataProgram hJ s h z m P.a previous (sd.rounds k₀)).bind fun d =>
      (dirApproxV3AuxBlockProgram P hJ s h z m d (sd.auxCov k₀)).bind fun block =>
        if block.1 then
          (dirApproxV3LoopProgram n (k₀ + 1) (some d)).map fun tail =>
            (tail.1, tail.2.1, (d, block) :: tail.2.2)
        else .done (false, some d, [(d, block)])

/-- The evaluations of one round: the Picard update and all `2 J²` auxiliary tests. -/
def dirApproxV3FullRoundCount (P : DirApproxParams) : ℕ :=
  dirApproxV3RoundCount P.J + 2 * P.J ^ 2 * (2 * P.Jcov)

/-- The number of score evaluations of a reached round. -/
def dirApproxV3RoundRecordCount (r : DirApproxV3RoundRecord P ι) : ℕ :=
  dirApproxV3RoundCount P.J + r.2.2.length * (2 * P.Jcov)

theorem dirApproxV3LoopProgram_atMost (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    CallsAtMost (n * dirApproxV3FullRoundCount P) (dirApproxV3LoopProgram P hJ s h z m sd n k₀ previous) := by
  induction n generalizing k₀ previous with
  | zero => exact .done _ _
  | succ n ih =>
    have hr := dirApproxV3RoundDataProgram_exactCalls hJ s h z m P.a previous (sd.rounds k₀)
    have hnext (d : CoarseArray P.J ι) :
        CallsAtMost ((2 * P.J ^ 2) * (2 * P.Jcov) + n * dirApproxV3FullRoundCount P)
          ((dirApproxV3AuxBlockProgram P hJ s h z m d (sd.auxCov k₀)).bind fun block =>
            if block.1 then
              (dirApproxV3LoopProgram P hJ s h z m sd n (k₀ + 1) (some d)).map fun tail =>
                (tail.1, tail.2.1, (d, block) :: tail.2.2)
            else .done (false, some d, [(d, block)])) := by
      refine CallsAtMost.bind (dirApproxV3AuxBlockProgram_atMost P hJ s h z m d _) _ ?_
      intro block
      split
      · exact (ih (k₀ + 1) (some d)).map _
      · exact .done _ _
    have := CallsAtMost.bind hr.atMost _ hnext
    unfold dirApproxV3LoopProgram
    convert this using 1
    unfold dirApproxV3FullRoundCount
    ring

/-- A completed loop's evaluations are the sum of the counts of its reached rounds; it reaches at most `n`
rounds, and exactly `n` if it passed. -/
theorem dirApproxV3LoopProgram_replies_length (n k₀ : ℕ) (previous : CoarseStored P.J ι)
    {r : DirApproxV3LoopResult P ι} {t : List (ScoreEvent ι)}
    (hr : Replies (dirApproxV3LoopProgram P hJ s h z m sd n k₀ previous) r t) :
    t.length = (r.2.2.map (dirApproxV3RoundRecordCount P)).sum ∧ r.2.2.length ≤ n ∧
      (r.1 = true → r.2.2.length = n) := by
  induction n generalizing k₀ previous r t with
  | zero =>
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp
  | succ n ih =>
    unfold dirApproxV3LoopProgram at hr
    obtain ⟨d, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
    have hl0 := (dirApproxV3RoundDataProgram_exactCalls hJ s h z m P.a previous
      (sd.rounds k₀)).replies_length h₀
    obtain ⟨block, t₂, t₃, h₂, h₃, rfl⟩ := (replies_bind_iff _ _ _ _).mp h₁
    have hl2 := (dirApproxV3AuxBlockProgram_replies_count P hJ s h z m d _ h₂).1
    by_cases hb : block.1 = true
    · simp only [hb, ite_true] at h₃
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp h₃
      obtain ⟨c1, c2, c3⟩ := ih (k₀ + 1) (some d) ht
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, hl0, hl2, c1, List.map_cons, List.sum_cons,
          dirApproxV3RoundRecordCount]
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
          List.sum_nil, dirApproxV3RoundRecordCount, List.append_nil, add_zero]
      · simp
      · intro hh; exact absurd hh (by simp)

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the loop. -/
def dirApproxV3LoopPotential : (n k₀ : ℕ) → CoarseStored P.J ι → DirApproxV3LoopResult P ι
  | 0, _, previous => (true, previous, [])
  | n + 1, k₀, previous =>
    let d := dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)
    let block := dirApproxV3AuxBlockPotential P hJ s h z m d score (sd.auxCov k₀)
    if block.1 then
      let tail := dirApproxV3LoopPotential n (k₀ + 1) (some d)
      (tail.1, tail.2.1, (d, block) :: tail.2.2)
    else (false, some d, [(d, block)])

/-- The raw events of the reached rounds: round events, then the reached auxiliary tests. -/
def dirApproxV3LoopEvents : (n k₀ : ℕ) → CoarseStored P.J ι → List (ScoreEvent ι)
  | 0, _, _ => []
  | n + 1, k₀, previous =>
    let d := dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)
    let block := dirApproxV3AuxBlockPotential P hJ s h z m d score (sd.auxCov k₀)
    dirApproxV3RoundEvents hJ s h z m P.a score previous (sd.rounds k₀) ++
      (dirApproxV3AuxBlockEvents P hJ s h z m d score (sd.auxCov k₀) ++
        if block.1 then dirApproxV3LoopEvents n (k₀ + 1) (some d) else [])

theorem run_dirApproxV3LoopProgram (ha : 0 < P.a) (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    run score (dirApproxV3LoopProgram P hJ s h z m sd n k₀ previous) =
      (dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous,
        dirApproxV3LoopEvents P hJ s h z m sd score n k₀ previous) := by
  induction n generalizing k₀ previous with
  | zero => rfl
  | succ n ih =>
    simp only [dirApproxV3LoopProgram, run_bind, run_dirApproxV3RoundDataProgram hJ s h z m P.a score,
      run_dirApproxV3AuxBlockProgram P hJ s h z m _ score ha]
    by_cases hb : (dirApproxV3AuxBlockPotential P hJ s h z m
        (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)) score (sd.auxCov k₀)).1 = true
    · simp only [hb, ite_true, run_map, ih]
      simp [dirApproxV3LoopPotential, dirApproxV3LoopEvents, hb]
    · simp [dirApproxV3LoopPotential, dirApproxV3LoopEvents, hb, ScoreProgram.run]

theorem dirApproxV3LoopEvents_length (ha : 0 < P.a) (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    (dirApproxV3LoopEvents P hJ s h z m sd score n k₀ previous).length =
      ((dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous).2.2.map
        (dirApproxV3RoundRecordCount P)).sum := by
  have hr := run_replies score (dirApproxV3LoopProgram P hJ s h z m sd n k₀ previous)
  rw [run_dirApproxV3LoopProgram P hJ s h z m sd score ha] at hr
  exact (dirApproxV3LoopProgram_replies_length P hJ s h z m sd n k₀ previous hr).1

theorem dirApproxV3LoopPotential_rounds (ha : 0 < P.a) (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    (dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous).2.2.length ≤ n ∧
      ((dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous).1 = true →
        (dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous).2.2.length = n) := by
  have hr := run_replies score (dirApproxV3LoopProgram P hJ s h z m sd n k₀ previous)
  rw [run_dirApproxV3LoopProgram P hJ s h z m sd score ha] at hr
  exact (dirApproxV3LoopProgram_replies_length P hJ s h z m sd n k₀ previous hr).2

/-- **The stored curve of the loop is the recurrence at the number of reached rounds**: after a rejection the
latest update is stored (and its tests failed); after a pass, `n` rounds. -/
theorem dirApproxV3LoopPotential_stored (n : ℕ) :
    (dirApproxV3LoopPotential P hJ s h z m sd score n 0 none).2.1 =
      dirApproxV3StoredRecurrence hJ s h z m P.a score sd.rounds
        (dirApproxV3LoopPotential P hJ s h z m sd score n 0 none).2.2.length := by
  -- general statement from round `k₀` with the recurrence's tail
  have key : ∀ (n k₀ : ℕ) (previous : CoarseStored P.J ι),
      previous = dirApproxV3StoredRecurrence hJ s h z m P.a score sd.rounds k₀ →
      (dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous).2.1 =
        dirApproxV3StoredRecurrence hJ s h z m P.a score sd.rounds
          (k₀ + (dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous).2.2.length) := by
    intro n
    induction n with
    | zero => intro k₀ previous hp; simpa [dirApproxV3LoopPotential] using hp
    | succ n ih =>
      intro k₀ previous hp
      subst hp
      simp only [dirApproxV3LoopPotential]
      split_ifs with hb
      · have := ih (k₀ + 1) (some (dirApproxV3RoundData hJ s h z m P.a score
          (dirApproxV3StoredRecurrence hJ s h z m P.a score sd.rounds k₀) (sd.rounds k₀))) rfl
        simp only [List.length_cons]
        rw [this]
        congr 1
        omega
      · simp [dirApproxV3StoredRecurrence]
  simpa using key n 0 none rfl

end Loop

/-! ### The coarse step -/

/-- The record of one v3 coarse local step.  `accepted` is true exactly when every test accepted; the stored curve is meaningful
(the predictor) when it is. -/
structure DirApproxV3CoarseResult (P : DirApproxParams) (ι : Type u) [Fintype ι] where
  prefixResult : DirApproxV3PrefixResult P.Jcov ι
  rounds : List (DirApproxV3RoundRecord P ι)
  stored : CoarseStored P.J ι
  loopPassed : Bool
  residual : Option (ApproxResidualRecord P.J P.Nval ι)
  accepted : Bool

section Step
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3Seeds P ι)

/-- **Algorithm `approximate-coarse-step` of `main_upper_v3`, without the reverse SDE step.** -/
def dirApproxV3CoarseProgram : ScoreProgram ι (DirApproxV3CoarseResult P ι) :=
  (dirApproxV3PrefixProgram P s h z sd).bind fun pr =>
    match pr with
    | .ready cache _ _ _ =>
      (dirApproxV3LoopProgram P hJ s h z cache sd P.K 0 none).bind fun loop =>
        if loop.1 then
          (dirApproxV3ResidualProgram hJ hNv s h z cache loop.2.1 P.a sd.residual).map
            fun res => ⟨pr, loop.2.2, loop.2.1, true, some res, approxAccepts res.statistic P.κres P.ε⟩
        else .done ⟨pr, loop.2.2, loop.2.1, false, none, false⟩
    | _ => .done ⟨pr, [], none, false, none, false⟩

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted coarse step. -/
def dirApproxV3CoarsePotential : DirApproxV3CoarseResult P ι :=
  match dirApproxV3PrefixPotential P s h z sd score with
  | .ready cache c0 c1 mix =>
    let loop := dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none
    if loop.1 then
      let res := dirApproxV3ResidualPotentialRecord hJ hNv s h z cache loop.2.1 P.a score sd.residual
      ⟨.ready cache c0 c1 mix, loop.2.2, loop.2.1, true, some res,
        approxAccepts res.statistic P.κres P.ε⟩
    else ⟨.ready cache c0 c1 mix, loop.2.2, loop.2.1, false, none, false⟩
  | pr => ⟨pr, [], none, false, none, false⟩

/-- The raw events of the interpreted coarse step: the prefix, then only the reached rounds, then the residual test if
every round passed. -/
def dirApproxV3CoarseEvents : List (ScoreEvent ι) :=
  dirApproxV3PrefixEvents P s h z sd score ++
    match dirApproxV3PrefixPotential P s h z sd score with
    | .ready cache _ _ _ =>
      let loop := dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none
      dirApproxV3LoopEvents P hJ s h z cache sd score P.K 0 none ++
        if loop.1 then
          dirApproxV3ResidualEvents hJ hNv s h z cache loop.2.1 P.a score sd.residual
        else []
    | _ => []

/-- **Interpreted v3 coarse local step.**  The result and the full raw trace are the proof denotations, which read the draws of
a stage only when it is reached. -/
theorem run_dirApproxV3CoarseProgram (ha : 0 < P.a) :
    run score (dirApproxV3CoarseProgram P hJ hNv s h z sd) =
      (dirApproxV3CoarsePotential P hJ hNv s h z sd score,
        dirApproxV3CoarseEvents P hJ hNv s h z sd score) := by
  unfold dirApproxV3CoarseProgram
  rw [run_bind, run_dirApproxV3PrefixProgram P s h z sd score ha]
  unfold dirApproxV3CoarsePotential dirApproxV3CoarseEvents
  generalize dirApproxV3PrefixPotential P s h z sd score = pr
  cases pr with
  | startRejected cache c0 => rfl
  | eulerRejected cache c0 c1 => rfl
  | mixedRejected cache c0 c1 mix => rfl
  | ready cache c0 c1 mix =>
    have hrun := run_dirApproxV3LoopProgram P hJ s h z cache sd score ha P.K 0 none
    simp only [run_bind, hrun]
    by_cases hl : (dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none).1 = true
    · simp only [hl, ite_true, run_map, run_dirApproxV3ResidualProgram]
    · simp only [hl]
      simp [ScoreProgram.run]

/-! ### Counts -/

/-- The prescribed allowance of one v3 coarse local step before the reverse SDE step: the prefix `5 + 4 J_cov` (raw cache, two
cache-centred covariance runs, the mixed-time test), `K_Pic` rounds of `J (J - 1) + 1 + 2 J² (2 J_cov)` evaluations (the
Picard update and all auxiliary tests), and the `J N_val + 1` validation estimates. -/
def dirApproxV3CoarseAllowance (P : DirApproxParams) : ℕ :=
  (1 + (2 * P.Jcov + (2 * P.Jcov + 4))) + P.K * dirApproxV3FullRoundCount P + (P.J * P.Nval + 1)

/-- **Allowance of the coarse step**: on every raw-reply path, at most `dirApproxV3CoarseAllowance P` score evaluations
occur. -/
theorem dirApproxV3CoarseProgram_atMost :
    CallsAtMost (dirApproxV3CoarseAllowance P) (dirApproxV3CoarseProgram P hJ hNv s h z sd) := by
  unfold dirApproxV3CoarseProgram dirApproxV3CoarseAllowance
  rw [show (1 + (2 * P.Jcov + (2 * P.Jcov + 4))) + P.K * dirApproxV3FullRoundCount P + (P.J * P.Nval + 1) =
      (1 + (2 * P.Jcov + (2 * P.Jcov + 4))) + (P.K * dirApproxV3FullRoundCount P + (P.J * P.Nval + 1)) by
      ring]
  refine CallsAtMost.bind (dirApproxV3PrefixProgram_atMost P s h z sd) _ fun pr => ?_
  cases pr with
  | startRejected cache c0 => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | eulerRejected cache c0 c1 => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | mixedRejected cache c0 c1 mix => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | ready cache c0 c1 mix =>
    refine CallsAtMost.bind (dirApproxV3LoopProgram_atMost P hJ s h z cache sd P.K 0 none) _ fun loop => ?_
    split
    · have hres := dirApproxV3ResidualProgram_exactCalls hJ hNv s h z cache loop.2.1 P.a (by omega)
        sd.residual
      exact (hres.map _).atMost
    · exact (CallsAtMost.done _ _).mono (Nat.zero_le _)

/-- The number of score evaluations of the stages recorded in a result. -/
def DirApproxV3CoarseResult.count {P : DirApproxParams} (r : DirApproxV3CoarseResult P ι) : ℕ :=
  r.prefixResult.count P.Jcov + (r.rounds.map (dirApproxV3RoundRecordCount P)).sum +
    (if r.residual.isSome then P.J * P.Nval + 1 else 0)

/-- **Exact evaluation count of the interpreted v3 coarse step, including early rejection**: the number of raw events is the sum
of the counts of the stages that were reached (prefix stages, reached rounds with their reached auxiliary tests, and the
residual test only if every round passed). -/
theorem dirApproxV3CoarseEvents_length (ha : 0 < P.a) :
    (dirApproxV3CoarseEvents P hJ hNv s h z sd score).length =
      (dirApproxV3CoarsePotential P hJ hNv s h z sd score).count := by
  have hp := dirApproxV3PrefixEvents_length P s h z sd score ha
  unfold dirApproxV3CoarseEvents dirApproxV3CoarsePotential
  generalize dirApproxV3PrefixPotential P s h z sd score = pr at hp
  cases pr with
  | startRejected cache c0 => simpa [DirApproxV3CoarseResult.count] using hp
  | eulerRejected cache c0 c1 => simpa [DirApproxV3CoarseResult.count] using hp
  | mixedRejected cache c0 c1 mix => simpa [DirApproxV3CoarseResult.count] using hp
  | ready cache c0 c1 mix =>
    have hl := dirApproxV3LoopEvents_length P hJ s h z cache sd score ha P.K 0 none
    by_cases hb : (dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none).1 = true
    · have hres := dirApproxV3ResidualEvents_length hJ hNv s h z cache
        (dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none).2.1 P.a score (by omega)
        sd.residual
      simp only [hb, ite_true, List.length_append, hp, hl, DirApproxV3CoarseResult.count,
        Option.isSome_some, hres]
      simp [DirApproxV3PrefixResult.count]
      omega
    · simp [hb, List.length_append, hp, hl, DirApproxV3CoarseResult.count,
        DirApproxV3PrefixResult.count]

/-- The stored curve of a coarse step is the recurrence at the number of reached rounds (in particular at `K_Pic` after
acceptance), with the raw cache. -/
theorem dirApproxV3CoarsePotential_stored (cache c0 c1 mix)
    (hpr : dirApproxV3PrefixPotential P s h z sd score = .ready cache c0 c1 mix) :
    (dirApproxV3CoarsePotential P hJ hNv s h z sd score).stored =
      dirApproxV3StoredRecurrence hJ s h z cache P.a score sd.rounds
        (dirApproxV3CoarsePotential P hJ hNv s h z sd score).rounds.length := by
  have hk := dirApproxV3LoopPotential_stored P hJ s h z cache sd score P.K
  unfold dirApproxV3CoarsePotential
  rw [hpr]
  dsimp only
  split_ifs <;> exact hk

end Step

/-! ### Semantics: decisions, the accepted run -/

section Semantics
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3Seeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- `accepted` as the nested decisions of the stages. -/
theorem dirApproxV3CoarsePotential_accepted_eq :
    (dirApproxV3CoarsePotential P hJ hNv s h z sd score).accepted =
      (let cache := Oracle.normalizedField score s z
       let c0 := dirApproxV3CovRecordOf score s P.a z cache P.Jcov sd.startCov
       let zE := Tests.cachedEulerPoint z cache (Real.exp (3 * h))
       let c1 := dirApproxV3CovRecordOf score (s + 3 * h) P.a zE (dirApproxV3LookAheadCenter h cache)
         P.Jcov sd.eulerCov
       let mix := approxMixedRecordOf score s z cache (Real.exp (3 * h)) P.a sd.mixed
       let loop := dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none
       let res := dirApproxV3ResidualPotentialRecord hJ hNv s h z cache loop.2.1 P.a score sd.residual
       if approxAccepts c0.run.statistic P.κmom P.L = true then
         if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache c1.run) P.κmom P.L = true then
           if approxAccepts mix.statistic P.κmix P.ℓmix = true then
             (if loop.1 = true then approxAccepts res.statistic P.κres P.ε else false)
           else false
         else false
       else false) := by
  simp only [dirApproxV3CoarsePotential, dirApproxV3PrefixPotential]
  split_ifs <;> simp_all

/-- The stored curve as the loop's curve if every prefix test accepted, else the Euler tag. -/
theorem dirApproxV3CoarsePotential_stored_eq :
    (dirApproxV3CoarsePotential P hJ hNv s h z sd score).stored =
      (let cache := Oracle.normalizedField score s z
       let c0 := dirApproxV3CovRecordOf score s P.a z cache P.Jcov sd.startCov
       let zE := Tests.cachedEulerPoint z cache (Real.exp (3 * h))
       let c1 := dirApproxV3CovRecordOf score (s + 3 * h) P.a zE (dirApproxV3LookAheadCenter h cache)
         P.Jcov sd.eulerCov
       let mix := approxMixedRecordOf score s z cache (Real.exp (3 * h)) P.a sd.mixed
       let loop := dirApproxV3LoopPotential P hJ s h z cache sd score P.K 0 none
       if approxAccepts c0.run.statistic P.κmom P.L = true then
         if approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache c1.run) P.κmom P.L = true then
           if approxAccepts mix.statistic P.κmix P.ℓmix = true then loop.2.1 else none
         else none
       else none) := by
  simp only [dirApproxV3CoarsePotential, dirApproxV3PrefixPotential]
  split_ifs <;> simp_all
  split <;> rfl

/-- Acceptance forces a ready prefix and a passed loop. -/
theorem dirApproxV3CoarsePotential_accepted_ready
    (hacc : (dirApproxV3CoarsePotential P hJ hNv s h z sd score).accepted = true) :
    ∃ cache c0 c1 mix, dirApproxV3PrefixPotential P s h z sd score = .ready cache c0 c1 mix ∧
      (dirApproxV3CoarsePotential P hJ hNv s h z sd score).loopPassed = true := by
  unfold dirApproxV3CoarsePotential at hacc ⊢
  cases hpr : dirApproxV3PrefixPotential P s h z sd score with
  | startRejected cache c0 => rw [hpr] at hacc; simp at hacc
  | eulerRejected cache c0 c1 => rw [hpr] at hacc; simp at hacc
  | mixedRejected cache c0 c1 mix => rw [hpr] at hacc; simp at hacc
  | ready cache c0 c1 mix =>
    refine ⟨cache, c0, c1, mix, rfl, ?_⟩
    rw [hpr] at hacc
    dsimp only at hacc ⊢
    split_ifs at hacc ⊢
    rfl

/-! #### Exact count of a passed step -/

theorem dirApproxV3AuxBlockPotential_length (m : EuclideanSpace ℝ ι) (values : CoarseArray P.J ι)
    (ha : 0 < P.a) (gc : Posterior.HullIndex P.J → Fin P.Jcov → E × E) :
    (dirApproxV3AuxBlockPotential P hJ s h z m values score gc).2.length ≤ 2 * P.J ^ 2 ∧
      ((dirApproxV3AuxBlockPotential P hJ s h z m values score gc).1 = true →
        (dirApproxV3AuxBlockPotential P hJ s h z m values score gc).2.length = 2 * P.J ^ 2) := by
  have hr := run_replies score (dirApproxV3AuxBlockProgram P hJ s h z m values gc)
  rw [run_dirApproxV3AuxBlockProgram P hJ s h z m values score ha] at hr
  exact (dirApproxV3AuxBlockProgram_replies_count P hJ s h z m values gc hr).2

/-- A passed loop of `n` rounds made exactly `n` full rounds. -/
theorem dirApproxV3LoopPotential_passed_count (m : EuclideanSpace ℝ ι) (ha : 0 < P.a) (n k₀ : ℕ)
    (previous : CoarseStored P.J ι) :
    (dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous).1 = true →
      ((dirApproxV3LoopPotential P hJ s h z m sd score n k₀ previous).2.2.map
        (dirApproxV3RoundRecordCount P)).sum = n * dirApproxV3FullRoundCount P := by
  induction n generalizing k₀ previous with
  | zero => intro _; simp [dirApproxV3LoopPotential]
  | succ n ih =>
    intro hp
    simp only [dirApproxV3LoopPotential] at hp ⊢
    by_cases hb : (dirApproxV3AuxBlockPotential P hJ s h z m
        (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)) score (sd.auxCov k₀)).1 = true
    · simp only [hb, ite_true] at hp ⊢
      have hlen := (dirApproxV3AuxBlockPotential_length P hJ s h z score m
        (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)) ha (sd.auxCov k₀)).2 hb
      have := ih (k₀ + 1) (some (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀))) hp
      simp only [List.map_cons, List.sum_cons, this, dirApproxV3RoundRecordCount, hlen]
      unfold dirApproxV3FullRoundCount
      ring
    · simp [hb] at hp

/-- **A coarse step that passed all rounds makes exactly the allowance**: the prefix `5 + 4 J_cov`, `K_Pic` full rounds, and
the `J N_val + 1` validation estimates. -/
theorem dirApproxV3Coarse_passed_count (ha : 0 < P.a)
    (hpass : (dirApproxV3CoarsePotential P hJ hNv s h z sd score).loopPassed = true) :
    (dirApproxV3CoarsePotential P hJ hNv s h z sd score).count = dirApproxV3CoarseAllowance P := by
  unfold dirApproxV3CoarsePotential at hpass ⊢
  cases hpr : dirApproxV3PrefixPotential P s h z sd score with
  | startRejected cache c0 => rw [hpr] at hpass; simp at hpass
  | eulerRejected cache c0 c1 => rw [hpr] at hpass; simp at hpass
  | mixedRejected cache c0 c1 mix => rw [hpr] at hpass; simp at hpass
  | ready cache c0 c1 mix =>
    rw [hpr] at hpass
    dsimp only at hpass ⊢
    split_ifs at hpass ⊢ with hl
    · have hc := dirApproxV3LoopPotential_passed_count P hJ s h z sd score cache ha P.K 0 none hl
      simp only [DirApproxV3CoarseResult.count, hc, Option.isSome_some, ite_true,
        DirApproxV3PrefixResult.count, dirApproxV3CoarseAllowance]
      ring

end Semantics

end SqrtDiffusion.Algorithm.Execution
