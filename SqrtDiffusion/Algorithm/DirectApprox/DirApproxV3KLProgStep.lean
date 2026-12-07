import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgLoop

/-! # `main_upper_v3` with the forward KL stage: the whole coarse local step (before the reverse SDE step)

`dirApproxV3KLCoarseProgram` is Algorithm `alg:approximate-coarse-step` of `main_upper_v3_sections` (`f52185f`) without its last line
(the reverse SDE step), in the manuscript's order, returning (immediately) as soon as a test rejects:

1. the raw cache `m̂_s^cache = m̂_s(z)` (one evaluation);
2. the starting covariance component `Ŝ_cov`, probes centred at the cache;
3. the second moment tests at the Euler points `j = 1, ..., J+1`, then the forward KL test on the stored arrays;
4. for `k = 0, …, K_Pic - 1`: the Picard update (one forward estimate per distinct node, centred at the rescaled cache), then the
   `2 J²` auxiliary points in order, each with its second moment test;
5. residual validation of `Z^P = Z^{[K_Pic]}`.

Stage 4 is the antithetic loop `dirApproxV3KLLoopProgram` (`DirApproxV3KLProgLoop.lean`: the v3 round data and residual programs, with
antithetic auxiliary tests); stage 5 is the unchanged v3 residual program.  The exact count of a step that passed all
tests is `dirApproxV3KLCoarseAllowance P = 1 + 2 J_cov (J+2) + K_Pic (J (J-1) + 1 + 4 J² J_cov) + (J N_val + 1)`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The record of one coarse local step with the forward KL stage.  `accepted` is true exactly when every test accepted; the stored
curve is meaningful (the predictor) when it is. -/
structure DirApproxV3KLCoarseResult (P : DirApproxParams) (ι : Type u) [Fintype ι] where
  prefixResult : DirApproxV3KLPrefixResult P ι
  rounds : List (DirApproxV3RoundRecord P ι)
  stored : CoarseStored P.J ι
  loopPassed : Bool
  residual : Option (ApproxResidualRecord P.J P.Nval ι)
  accepted : Bool

section Step
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)

/-- **Algorithm `approximate-coarse-step` of `main_upper_v3_sections` (forward KL form), without the reverse SDE step.** -/
def dirApproxV3KLCoarseProgram : ScoreProgram ι (DirApproxV3KLCoarseResult P ι) :=
  (dirApproxV3KLPrefixProgram P s h z sd).bind fun pr =>
    match pr with
    | .ready cache _ _ =>
      (dirApproxV3KLLoopProgram P hJ s h z cache sd P.K 0 none).bind fun loop =>
        if loop.1 then
          (dirApproxV3ResidualProgram hJ hNv s h z cache loop.2.1 P.a sd.residual).map
            fun res => ⟨pr, loop.2.2, loop.2.1, true, some res, approxAccepts res.statistic P.κres P.ε⟩
        else .done ⟨pr, loop.2.2, loop.2.1, false, none, false⟩
    | _ => .done ⟨pr, [], none, false, none, false⟩

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted coarse step. -/
def dirApproxV3KLCoarsePotential : DirApproxV3KLCoarseResult P ι :=
  match dirApproxV3KLPrefixPotential P s h z sd score with
  | .ready cache c0 cs =>
    let loop := dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none
    if loop.1 then
      let res := dirApproxV3ResidualPotentialRecord hJ hNv s h z cache loop.2.1 P.a score sd.residual
      ⟨.ready cache c0 cs, loop.2.2, loop.2.1, true, some res, approxAccepts res.statistic P.κres P.ε⟩
    else ⟨.ready cache c0 cs, loop.2.2, loop.2.1, false, none, false⟩
  | pr => ⟨pr, [], none, false, none, false⟩

/-- The raw events of the interpreted coarse step: the prefix, then only the reached rounds, then the residual test if every
round passed. -/
def dirApproxV3KLCoarseEvents : List (ScoreEvent ι) :=
  dirApproxV3KLPrefixEvents P s h z sd score ++
    match dirApproxV3KLPrefixPotential P s h z sd score with
    | .ready cache _ _ =>
      let loop := dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none
      dirApproxV3KLLoopEvents P hJ s h z cache sd score P.K 0 none ++
        if loop.1 then dirApproxV3ResidualEvents hJ hNv s h z cache loop.2.1 P.a score sd.residual else []
    | _ => []

/-- **Interpreted coarse local step with the forward KL stage.**  The result and the full raw trace are the proof denotations,
which read the draws of a stage only when it is reached. -/
theorem run_dirApproxV3KLCoarseProgram (ha : 0 < P.a) :
    run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd) =
      (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score,
        dirApproxV3KLCoarseEvents P hJ hNv s h z sd score) := by
  unfold dirApproxV3KLCoarseProgram
  rw [run_bind, run_dirApproxV3KLPrefixProgram P s h z sd score ha]
  unfold dirApproxV3KLCoarsePotential dirApproxV3KLCoarseEvents
  generalize dirApproxV3KLPrefixPotential P s h z sd score = pr
  cases pr with
  | startRejected cache c0 => rfl
  | eulerRejected cache c0 cs => rfl
  | klRejected cache c0 cs => rfl
  | ready cache c0 cs =>
    have hrun := run_dirApproxV3KLLoopProgram P hJ s h z cache sd score ha P.K 0 none
    simp only [run_bind, hrun]
    by_cases hl : (dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none).1 = true
    · simp only [hl, ite_true, run_map, run_dirApproxV3ResidualProgram]
    · simp only [hl]
      simp [ScoreProgram.run]

/-! ### Counts -/

/-- The prescribed allowance of one coarse local step with the forward KL stage before the reverse SDE step: the prefix
`1 + 2 J_cov + (J + 1)(2 J_cov)` (raw cache, the starting run, the second moment tests at the `J + 1` Euler points, the KL test
without evaluations), `K_Pic` rounds of `J (J - 1) + 1 + 2 J² (2 J_cov)` evaluations, and the `J N_val + 1` validation
estimates. -/
def dirApproxV3KLCoarseAllowance (P : DirApproxParams) : ℕ :=
  (1 + (2 * P.Jcov + (P.J + 1) * (2 * P.Jcov))) + P.K * dirApproxV3FullRoundCount P + (P.J * P.Nval + 1)

/-- **Allowance of the coarse step**: on every raw-reply path, at most `dirApproxV3KLCoarseAllowance P` score evaluations
occur. -/
theorem dirApproxV3KLCoarseProgram_atMost :
    CallsAtMost (dirApproxV3KLCoarseAllowance P) (dirApproxV3KLCoarseProgram P hJ hNv s h z sd) := by
  unfold dirApproxV3KLCoarseProgram dirApproxV3KLCoarseAllowance
  rw [show (1 + (2 * P.Jcov + (P.J + 1) * (2 * P.Jcov))) + P.K * dirApproxV3FullRoundCount P + (P.J * P.Nval + 1) =
      (1 + (2 * P.Jcov + (P.J + 1) * (2 * P.Jcov))) + (P.K * dirApproxV3FullRoundCount P + (P.J * P.Nval + 1)) by
      ring]
  refine CallsAtMost.bind (dirApproxV3KLPrefixProgram_atMost P s h z sd) _ fun pr => ?_
  cases pr with
  | startRejected cache c0 => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | eulerRejected cache c0 cs => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | klRejected cache c0 cs => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | ready cache c0 cs =>
    refine CallsAtMost.bind (dirApproxV3KLLoopProgram_atMost P hJ s h z cache sd P.K 0 none) _ fun loop => ?_
    split
    · have hres := dirApproxV3ResidualProgram_exactCalls hJ hNv s h z cache loop.2.1 P.a (by omega)
        sd.residual
      exact (hres.map _).atMost
    · exact (CallsAtMost.done _ _).mono (Nat.zero_le _)

/-- The number of score evaluations of the stages recorded in a result. -/
def DirApproxV3KLCoarseResult.count {P : DirApproxParams} (r : DirApproxV3KLCoarseResult P ι) : ℕ :=
  r.prefixResult.count P + (r.rounds.map (dirApproxV3RoundRecordCount P)).sum +
    (if r.residual.isSome then P.J * P.Nval + 1 else 0)

/-- **Exact evaluation count of the interpreted coarse step, including early rejection**: the number of raw events is the sum of
the counts of the stages that were reached (prefix stages, reached rounds with their reached auxiliary tests, and the residual
test only if every round passed). -/
theorem dirApproxV3KLCoarseEvents_length (ha : 0 < P.a) :
    (dirApproxV3KLCoarseEvents P hJ hNv s h z sd score).length =
      (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).count := by
  have hp := dirApproxV3KLPrefixEvents_length P s h z sd score ha
  unfold dirApproxV3KLCoarseEvents dirApproxV3KLCoarsePotential
  generalize dirApproxV3KLPrefixPotential P s h z sd score = pr at hp
  cases pr with
  | startRejected cache c0 => simpa [DirApproxV3KLCoarseResult.count] using hp
  | eulerRejected cache c0 cs => simpa [DirApproxV3KLCoarseResult.count] using hp
  | klRejected cache c0 cs => simpa [DirApproxV3KLCoarseResult.count] using hp
  | ready cache c0 cs =>
    have hl := dirApproxV3KLLoopEvents_length P hJ s h z cache sd score ha P.K 0 none
    by_cases hb : (dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none).1 = true
    · have hres := dirApproxV3ResidualEvents_length hJ hNv s h z cache
        (dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none).2.1 P.a score (by omega)
        sd.residual
      simp only [hb, ite_true, List.length_append, hp, hl, DirApproxV3KLCoarseResult.count,
        Option.isSome_some, hres]
      simp only [DirApproxV3KLPrefixResult.count]
      ring
    · simp [hb, List.length_append, hp, hl, DirApproxV3KLCoarseResult.count,
        DirApproxV3KLPrefixResult.count]

/-- The stored curve of a coarse step is the recurrence at the number of reached rounds (in particular at `K_Pic` after
acceptance), with the raw cache. -/
theorem dirApproxV3KLCoarsePotential_stored (cache c0 cs)
    (hpr : dirApproxV3KLPrefixPotential P s h z sd score = .ready cache c0 cs) :
    (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).stored =
      dirApproxV3StoredRecurrence hJ s h z cache P.a score sd.rounds
        (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).rounds.length := by
  have hk := dirApproxV3KLLoopPotential_stored P hJ s h z cache sd score P.K
  unfold dirApproxV3KLCoarsePotential
  rw [hpr]
  dsimp only
  split_ifs <;> exact hk

end Step

/-! ### Semantics: decisions, the accepted run -/

section Semantics
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- `accepted` as the nested decisions of the stages. -/
theorem dirApproxV3KLCoarsePotential_accepted_eq :
    (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).accepted =
      (let cache := Oracle.normalizedField score s z
       let c0 := dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)
       let blk := dirApproxV3KLEulerBlockPotential P s h z cache sd score
       let loop := dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none
       let res := dirApproxV3ResidualPotentialRecord hJ hNv s h z cache loop.2.1 P.a score sd.residual
       if approxAccepts c0.run.statistic P.κmom P.L = true then
         if blk.1 = true then
           if dirApproxV3KLAccept P h z cache c0 blk.2 = true then
             (if loop.1 = true then approxAccepts res.statistic P.κres P.ε else false)
           else false
         else false
       else false) := by
  simp only [dirApproxV3KLCoarsePotential, dirApproxV3KLPrefixPotential, dirApproxV3KLAfterStartPotential]
  split_ifs <;> simp_all

/-- The stored curve as the loop's curve if every prefix test accepted, else the Euler tag. -/
theorem dirApproxV3KLCoarsePotential_stored_eq :
    (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).stored =
      (let cache := Oracle.normalizedField score s z
       let c0 := dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)
       let blk := dirApproxV3KLEulerBlockPotential P s h z cache sd score
       let loop := dirApproxV3KLLoopPotential P hJ s h z cache sd score P.K 0 none
       if approxAccepts c0.run.statistic P.κmom P.L = true then
         if blk.1 = true then
           if dirApproxV3KLAccept P h z cache c0 blk.2 = true then loop.2.1 else none
         else none
       else none) := by
  simp only [dirApproxV3KLCoarsePotential, dirApproxV3KLPrefixPotential, dirApproxV3KLAfterStartPotential]
  split_ifs <;> simp_all
  split <;> rfl

/-- Acceptance forces a ready prefix and a passed loop. -/
theorem dirApproxV3KLCoarsePotential_accepted_ready
    (hacc : (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).accepted = true) :
    ∃ cache c0 cs, dirApproxV3KLPrefixPotential P s h z sd score = .ready cache c0 cs ∧
      (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).loopPassed = true := by
  unfold dirApproxV3KLCoarsePotential at hacc ⊢
  cases hpr : dirApproxV3KLPrefixPotential P s h z sd score with
  | startRejected cache c0 => rw [hpr] at hacc; simp at hacc
  | eulerRejected cache c0 cs => rw [hpr] at hacc; simp at hacc
  | klRejected cache c0 cs => rw [hpr] at hacc; simp at hacc
  | ready cache c0 cs =>
    refine ⟨cache, c0, cs, rfl, ?_⟩
    rw [hpr] at hacc
    dsimp only at hacc ⊢
    split_ifs at hacc ⊢
    rfl

/-- **A coarse step that passed all rounds makes exactly the allowance**: the prefix `1 + 2 J_cov (J + 2)`, `K_Pic` full rounds,
and the `J N_val + 1` validation estimates. -/
theorem dirApproxV3KLCoarse_passed_count (ha : 0 < P.a)
    (hpass : (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).loopPassed = true) :
    (dirApproxV3KLCoarsePotential P hJ hNv s h z sd score).count = dirApproxV3KLCoarseAllowance P := by
  unfold dirApproxV3KLCoarsePotential at hpass ⊢
  cases hpr : dirApproxV3KLPrefixPotential P s h z sd score with
  | startRejected cache c0 => rw [hpr] at hpass; simp at hpass
  | eulerRejected cache c0 cs => rw [hpr] at hpass; simp at hpass
  | klRejected cache c0 cs => rw [hpr] at hpass; simp at hpass
  | ready cache c0 cs =>
    rw [hpr] at hpass
    dsimp only at hpass ⊢
    split_ifs at hpass ⊢ with hl
    · have hc := dirApproxV3KLLoopPotential_passed_count P hJ s h z sd score cache ha P.K 0 none hl
      simp only [DirApproxV3KLCoarseResult.count, hc, Option.isSome_some, ite_true,
        DirApproxV3KLPrefixResult.count, dirApproxV3KLCoarseAllowance]
      ring

end Semantics

end SqrtDiffusion.Algorithm.Execution
