import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgCov
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgPrefix

/-! # `main_upper_v3` with the forward KL stage: antithetic auxiliary tests and the Picard loop

The auxiliary second moment tests of the coarse step (`eq:approximate-auxiliary-points`) use the antithetic cached run
`dirApproxV3KLCovProgram` (probes `(m̂⁺ - m̂⁻)/(2√a)`, directions `G_i ~ N(0,I)`), and the Picard loop reads these directions
(`DirApproxV3KLSeeds.auxGauss`).  The programs, records, counts and interpretation theorems are those of
`DirApproxV3ProgStage.lean` / `DirApproxV3ProgStep.lean` (second moment test acceptance `dirApproxV3AuxAccept`, round data,
`dirApproxV3FullRoundCount`, `dirApproxV3RoundRecordCount` are reused) with the covariance run replaced.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

section AuxTest
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
  (values : CoarseArray P.J ι)

/-- The second moment test at one auxiliary point: a cached covariance run at `x^{aux}` with probes centred at
`m̂_{u₊}^cache` (`2 J_cov` evaluations); the retained first probe needs no other evaluation. -/
def dirApproxV3KLAuxTestProgram (gc : Fin P.Jcov → EuclideanSpace ℝ ι)
    (k : Posterior.HullIndex P.J) : ScoreProgram ι (DirApproxV3AuxRecord P.Jcov P.J ι) :=
  (dirApproxV3KLCovProgram (s + 3 * h) P.a (dirApproxAuxQueryPoint P hJ h z m values k)
      (dirApproxV3LookAheadCenter h m) P.Jcov gc).map fun c => (k, c)

/-- The block of the `2 J²` auxiliary tests of one update, in the order of `coarseAuxOrdinal`, stopping at the first
rejection. -/
def dirApproxV3KLAuxBlockProgram
    (gc : Posterior.HullIndex P.J → Fin P.Jcov → EuclideanSpace ℝ ι) :
    ScoreProgram ι (Bool × List (DirApproxV3AuxRecord P.Jcov P.J ι)) :=
  untilReject (dirApproxV3AuxAccept P h m) (2 * P.J ^ 2) fun l =>
    dirApproxV3KLAuxTestProgram P hJ s h z m values (gc ((coarseAuxOrdinal P.J).symm l))
      ((coarseAuxOrdinal P.J).symm l)

theorem dirApproxV3KLAuxTestProgram_exactCalls (gc : Fin P.Jcov → E) (k : Posterior.HullIndex P.J) :
    ExactCalls (2 * P.Jcov) (dirApproxV3KLAuxTestProgram P hJ s h z m values gc k) :=
  (dirApproxV3KLCovProgram_exactCalls _ _ _ _ _ _).map _

/-- The block makes at most `2 J² (2 J_cov)` evaluations. -/
theorem dirApproxV3KLAuxBlockProgram_atMost
    (gc : Posterior.HullIndex P.J → Fin P.Jcov → E) :
    CallsAtMost ((2 * P.J ^ 2) * (2 * P.Jcov)) (dirApproxV3KLAuxBlockProgram P hJ s h z m values gc) :=
  untilReject_atMost _ _ _ _ fun _ =>
    (dirApproxV3KLAuxTestProgram_exactCalls P hJ s h z m values _ _).atMost

/-- **A completed block makes `(number of reached tests) (2 J_cov)` evaluations**; it reaches at most `2 J²` tests, and
exactly `2 J²` when it returns success. -/
theorem dirApproxV3KLAuxBlockProgram_replies_count (gc : Posterior.HullIndex P.J → Fin P.Jcov → E)
    {r : Bool × List (DirApproxV3AuxRecord P.Jcov P.J ι)} {trace : List (ScoreEvent ι)}
    (hr : Replies (dirApproxV3KLAuxBlockProgram P hJ s h z m values gc) r trace) :
    trace.length = r.2.length * (2 * P.Jcov) ∧ r.2.length ≤ 2 * P.J ^ 2 ∧
      (r.1 = true → r.2.length = 2 * P.J ^ 2) :=
  untilReject_replies_count _ _ _ _
    (fun _ => dirApproxV3KLAuxTestProgram_exactCalls P hJ s h z m values _ _) hr

/-! #### Interpreted block -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted test at an auxiliary point. -/
def dirApproxV3KLAuxPotentialRecord (gc : Fin P.Jcov → E) (k : Posterior.HullIndex P.J) :
    DirApproxV3AuxRecord P.Jcov P.J ι :=
  (k, dirApproxV3KLCovRecordOf score (s + 3 * h) P.a (dirApproxAuxQueryPoint P hJ h z m values k)
    (dirApproxV3LookAheadCenter h m) P.Jcov gc)

/-- The raw events of the interpreted test at an auxiliary point. -/
def dirApproxV3KLAuxEvents (gc : Fin P.Jcov → E) (k : Posterior.HullIndex P.J) :
    List (ScoreEvent ι) :=
  dirApproxV3KLCovEvents score (s + 3 * h) P.a (dirApproxAuxQueryPoint P hJ h z m values k)
    (dirApproxV3LookAheadCenter h m) P.Jcov gc

theorem run_dirApproxV3KLAuxTestProgram (ha : 0 < P.a) (gc : Fin P.Jcov → E)
    (k : Posterior.HullIndex P.J) :
    run score (dirApproxV3KLAuxTestProgram P hJ s h z m values gc k) =
      (dirApproxV3KLAuxPotentialRecord P hJ s h z m values score gc k,
        dirApproxV3KLAuxEvents P hJ s h z m values score gc k) := by
  unfold dirApproxV3KLAuxTestProgram
  rw [run_map, run_dirApproxV3KLCovProgram score _ P.a ha]
  rfl

/-- The result of the interpreted block: the reached records, and whether all `2 J²` tests passed. -/
def dirApproxV3KLAuxBlockPotential (gc : Posterior.HullIndex P.J → Fin P.Jcov → E) :
    Bool × List (DirApproxV3AuxRecord P.Jcov P.J ι) :=
  untilRejectValues (dirApproxV3AuxAccept P h m) (2 * P.J ^ 2) fun l =>
    dirApproxV3KLAuxPotentialRecord P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
      ((coarseAuxOrdinal P.J).symm l)

/-- The raw events of the reached auxiliary tests, in order. -/
def dirApproxV3KLAuxBlockEvents (gc : Posterior.HullIndex P.J → Fin P.Jcov → E) :
    List (ScoreEvent ι) :=
  ((List.ofFn fun l : Fin (2 * P.J ^ 2) =>
      dirApproxV3KLAuxEvents P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
        ((coarseAuxOrdinal P.J).symm l)).take
    (dirApproxV3KLAuxBlockPotential P hJ s h z m values score gc).2.length).flatten

theorem run_dirApproxV3KLAuxBlockProgram (ha : 0 < P.a)
    (gc : Posterior.HullIndex P.J → Fin P.Jcov → E) :
    run score (dirApproxV3KLAuxBlockProgram P hJ s h z m values gc) =
      (dirApproxV3KLAuxBlockPotential P hJ s h z m values score gc,
        dirApproxV3KLAuxBlockEvents P hJ s h z m values score gc) := by
  unfold dirApproxV3KLAuxBlockProgram dirApproxV3KLAuxBlockPotential dirApproxV3KLAuxBlockEvents
  exact approxRun_untilReject score (dirApproxV3AuxAccept P h m) (2 * P.J ^ 2) _ _ _
    (fun l => run_dirApproxV3KLAuxTestProgram P hJ s h z m values score ha _ _)

/-- A block returns exactly a prefix of the potential records, ending at the first rejection. -/
theorem dirApproxV3KLAuxBlockPotential_prefix (gc : Posterior.HullIndex P.J → Fin P.Jcov → E) :
    (dirApproxV3KLAuxBlockPotential P hJ s h z m values score gc).2 =
      (List.ofFn fun l : Fin (2 * P.J ^ 2) =>
        dirApproxV3KLAuxPotentialRecord P hJ s h z m values score (gc ((coarseAuxOrdinal P.J).symm l))
          ((coarseAuxOrdinal P.J).symm l)).take
        (dirApproxV3KLAuxBlockPotential P hJ s h z m values score gc).2.length := by
  unfold dirApproxV3KLAuxBlockPotential
  exact untilRejectValues_take _ _ _

end AuxTest

section Loop
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
  (sd : DirApproxV3KLSeeds P ι)

/-- The rounds `k₀, k₀ + 1, …, k₀ + n - 1`, each followed by its auxiliary block; the loop stops at the first
block with a rejection, after storing that round's update. -/
def dirApproxV3KLLoopProgram : (n k₀ : ℕ) → CoarseStored P.J ι →
    ScoreProgram ι (DirApproxV3LoopResult P ι)
  | 0, _, previous => .done (true, previous, [])
  | n + 1, k₀, previous =>
    (dirApproxV3RoundDataProgram hJ s h z m P.a previous (sd.rounds k₀)).bind fun d =>
      (dirApproxV3KLAuxBlockProgram P hJ s h z m d (sd.auxGauss k₀)).bind fun block =>
        if block.1 then
          (dirApproxV3KLLoopProgram n (k₀ + 1) (some d)).map fun tail =>
            (tail.1, tail.2.1, (d, block) :: tail.2.2)
        else .done (false, some d, [(d, block)])

theorem dirApproxV3KLLoopProgram_atMost (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    CallsAtMost (n * dirApproxV3FullRoundCount P) (dirApproxV3KLLoopProgram P hJ s h z m sd n k₀ previous) := by
  induction n generalizing k₀ previous with
  | zero => exact .done _ _
  | succ n ih =>
    have hr := dirApproxV3RoundDataProgram_exactCalls hJ s h z m P.a previous (sd.rounds k₀)
    have hnext (d : CoarseArray P.J ι) :
        CallsAtMost ((2 * P.J ^ 2) * (2 * P.Jcov) + n * dirApproxV3FullRoundCount P)
          ((dirApproxV3KLAuxBlockProgram P hJ s h z m d (sd.auxGauss k₀)).bind fun block =>
            if block.1 then
              (dirApproxV3KLLoopProgram P hJ s h z m sd n (k₀ + 1) (some d)).map fun tail =>
                (tail.1, tail.2.1, (d, block) :: tail.2.2)
            else .done (false, some d, [(d, block)])) := by
      refine CallsAtMost.bind (dirApproxV3KLAuxBlockProgram_atMost P hJ s h z m d _) _ ?_
      intro block
      split
      · exact (ih (k₀ + 1) (some d)).map _
      · exact .done _ _
    have := CallsAtMost.bind hr.atMost _ hnext
    unfold dirApproxV3KLLoopProgram
    convert this using 1
    unfold dirApproxV3FullRoundCount
    ring

/-- A completed loop's evaluations are the sum of the counts of its reached rounds; it reaches at most `n`
rounds, and exactly `n` if it passed. -/
theorem dirApproxV3KLLoopProgram_replies_length (n k₀ : ℕ) (previous : CoarseStored P.J ι)
    {r : DirApproxV3LoopResult P ι} {t : List (ScoreEvent ι)}
    (hr : Replies (dirApproxV3KLLoopProgram P hJ s h z m sd n k₀ previous) r t) :
    t.length = (r.2.2.map (dirApproxV3RoundRecordCount P)).sum ∧ r.2.2.length ≤ n ∧
      (r.1 = true → r.2.2.length = n) := by
  induction n generalizing k₀ previous r t with
  | zero =>
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp
  | succ n ih =>
    unfold dirApproxV3KLLoopProgram at hr
    obtain ⟨d, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
    have hl0 := (dirApproxV3RoundDataProgram_exactCalls hJ s h z m P.a previous
      (sd.rounds k₀)).replies_length h₀
    obtain ⟨block, t₂, t₃, h₂, h₃, rfl⟩ := (replies_bind_iff _ _ _ _).mp h₁
    have hl2 := (dirApproxV3KLAuxBlockProgram_replies_count P hJ s h z m d _ h₂).1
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
def dirApproxV3KLLoopPotential : (n k₀ : ℕ) → CoarseStored P.J ι → DirApproxV3LoopResult P ι
  | 0, _, previous => (true, previous, [])
  | n + 1, k₀, previous =>
    let d := dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)
    let block := dirApproxV3KLAuxBlockPotential P hJ s h z m d score (sd.auxGauss k₀)
    if block.1 then
      let tail := dirApproxV3KLLoopPotential n (k₀ + 1) (some d)
      (tail.1, tail.2.1, (d, block) :: tail.2.2)
    else (false, some d, [(d, block)])

/-- The raw events of the reached rounds: round events, then the reached auxiliary tests. -/
def dirApproxV3KLLoopEvents : (n k₀ : ℕ) → CoarseStored P.J ι → List (ScoreEvent ι)
  | 0, _, _ => []
  | n + 1, k₀, previous =>
    let d := dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)
    let block := dirApproxV3KLAuxBlockPotential P hJ s h z m d score (sd.auxGauss k₀)
    dirApproxV3RoundEvents hJ s h z m P.a score previous (sd.rounds k₀) ++
      (dirApproxV3KLAuxBlockEvents P hJ s h z m d score (sd.auxGauss k₀) ++
        if block.1 then dirApproxV3KLLoopEvents n (k₀ + 1) (some d) else [])

theorem run_dirApproxV3KLLoopProgram (ha : 0 < P.a) (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    run score (dirApproxV3KLLoopProgram P hJ s h z m sd n k₀ previous) =
      (dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous,
        dirApproxV3KLLoopEvents P hJ s h z m sd score n k₀ previous) := by
  induction n generalizing k₀ previous with
  | zero => rfl
  | succ n ih =>
    simp only [dirApproxV3KLLoopProgram, run_bind, run_dirApproxV3RoundDataProgram hJ s h z m P.a score,
      run_dirApproxV3KLAuxBlockProgram P hJ s h z m _ score ha]
    by_cases hb : (dirApproxV3KLAuxBlockPotential P hJ s h z m
        (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)) score (sd.auxGauss k₀)).1 = true
    · simp only [hb, ite_true, run_map, ih]
      simp [dirApproxV3KLLoopPotential, dirApproxV3KLLoopEvents, hb]
    · simp [dirApproxV3KLLoopPotential, dirApproxV3KLLoopEvents, hb, ScoreProgram.run]

theorem dirApproxV3KLLoopEvents_length (ha : 0 < P.a) (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    (dirApproxV3KLLoopEvents P hJ s h z m sd score n k₀ previous).length =
      ((dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous).2.2.map
        (dirApproxV3RoundRecordCount P)).sum := by
  have hr := run_replies score (dirApproxV3KLLoopProgram P hJ s h z m sd n k₀ previous)
  rw [run_dirApproxV3KLLoopProgram P hJ s h z m sd score ha] at hr
  exact (dirApproxV3KLLoopProgram_replies_length P hJ s h z m sd n k₀ previous hr).1

theorem dirApproxV3KLLoopPotential_rounds (ha : 0 < P.a) (n k₀ : ℕ) (previous : CoarseStored P.J ι) :
    (dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous).2.2.length ≤ n ∧
      ((dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous).1 = true →
        (dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous).2.2.length = n) := by
  have hr := run_replies score (dirApproxV3KLLoopProgram P hJ s h z m sd n k₀ previous)
  rw [run_dirApproxV3KLLoopProgram P hJ s h z m sd score ha] at hr
  exact (dirApproxV3KLLoopProgram_replies_length P hJ s h z m sd n k₀ previous hr).2

/-- **The stored curve of the loop is the recurrence at the number of reached rounds**: after a rejection the
latest update is stored (and its tests failed); after a pass, `n` rounds. -/
theorem dirApproxV3KLLoopPotential_stored (n : ℕ) :
    (dirApproxV3KLLoopPotential P hJ s h z m sd score n 0 none).2.1 =
      dirApproxV3StoredRecurrence hJ s h z m P.a score sd.rounds
        (dirApproxV3KLLoopPotential P hJ s h z m sd score n 0 none).2.2.length := by
  -- general statement from round `k₀` with the recurrence's tail
  have key : ∀ (n k₀ : ℕ) (previous : CoarseStored P.J ι),
      previous = dirApproxV3StoredRecurrence hJ s h z m P.a score sd.rounds k₀ →
      (dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous).2.1 =
        dirApproxV3StoredRecurrence hJ s h z m P.a score sd.rounds
          (k₀ + (dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous).2.2.length) := by
    intro n
    induction n with
    | zero => intro k₀ previous hp; simpa [dirApproxV3KLLoopPotential] using hp
    | succ n ih =>
      intro k₀ previous hp
      subst hp
      simp only [dirApproxV3KLLoopPotential]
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

section Semantics
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem dirApproxV3KLAuxBlockPotential_length (m : EuclideanSpace ℝ ι) (values : CoarseArray P.J ι)
    (ha : 0 < P.a) (gc : Posterior.HullIndex P.J → Fin P.Jcov → E) :
    (dirApproxV3KLAuxBlockPotential P hJ s h z m values score gc).2.length ≤ 2 * P.J ^ 2 ∧
      ((dirApproxV3KLAuxBlockPotential P hJ s h z m values score gc).1 = true →
        (dirApproxV3KLAuxBlockPotential P hJ s h z m values score gc).2.length = 2 * P.J ^ 2) := by
  have hr := run_replies score (dirApproxV3KLAuxBlockProgram P hJ s h z m values gc)
  rw [run_dirApproxV3KLAuxBlockProgram P hJ s h z m values score ha] at hr
  exact (dirApproxV3KLAuxBlockProgram_replies_count P hJ s h z m values gc hr).2

/-- A passed loop of `n` rounds made exactly `n` full rounds. -/
theorem dirApproxV3KLLoopPotential_passed_count (m : EuclideanSpace ℝ ι) (ha : 0 < P.a) (n k₀ : ℕ)
    (previous : CoarseStored P.J ι) :
    (dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous).1 = true →
      ((dirApproxV3KLLoopPotential P hJ s h z m sd score n k₀ previous).2.2.map
        (dirApproxV3RoundRecordCount P)).sum = n * dirApproxV3FullRoundCount P := by
  induction n generalizing k₀ previous with
  | zero => intro _; simp [dirApproxV3KLLoopPotential]
  | succ n ih =>
    intro hp
    simp only [dirApproxV3KLLoopPotential] at hp ⊢
    by_cases hb : (dirApproxV3KLAuxBlockPotential P hJ s h z m
        (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)) score (sd.auxGauss k₀)).1 = true
    · simp only [hb, ite_true] at hp ⊢
      have hlen := (dirApproxV3KLAuxBlockPotential_length P hJ s h z score m
        (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀)) ha (sd.auxGauss k₀)).2 hb
      have := ih (k₀ + 1) (some (dirApproxV3RoundData hJ s h z m P.a score previous (sd.rounds k₀))) hp
      simp only [List.map_cons, List.sum_cons, this, dirApproxV3RoundRecordCount, hlen]
      unfold dirApproxV3FullRoundCount
      ring
    · simp [hb] at hp


end Semantics

end SqrtDiffusion.Algorithm.Execution
