import SqrtDiffusion.Algorithm.Execution.ApproxLocalLoop

/-! # The whole coarse local step with approximate scores, up to the reverse SDE step

`approxCoarseProgram` is Algorithm `approximate-coarse-step` of the pinned manuscript without its
final line: prefix tests (covariance at `(s, z)`, cached estimate, covariance and mean displacement
at the Euler look-ahead point, mixed-time Jeffreys), the `K_Pic` Picard rounds with their auxiliary
covariance and equal-time tests, and the residual test.  Any rejection returns immediately
(`Fail`).  The result is the full record of the executed stages; on acceptance it contains the
stored retained predictor `Z^P` and the cached estimate `m̂_s^cache`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The record of one coarse local step.  `accepted` is true exactly when every test accepted; the
stored curve is meaningful (the retained predictor) when it is. -/
structure ApproxCoarseResult (P : ApproxStepParams) (N M : ℕ) (ι : Type u) [Fintype ι] where
  prefixResult : ApproxPrefixResult P.Jcov ι
  rounds : List (ApproxRoundRecord P.Jcov N M ι)
  stored : ApproxStored N M ι
  loopPassed : Bool
  residual : Option (ApproxResidualRecord M P.Nval ι)
  accepted : Bool

variable {N M : ℕ} (hN : 0 < N) (P : ApproxStepParams) (hNv : 0 < P.Nval) (s h : ℝ)
  (mesh : Fin (M + 1) → ℝ) (z : EuclideanSpace ℝ ι) (sd : ApproxCoarseSeeds P N M ι)

/-- **Algorithm `approximate-coarse-step`, without the reverse SDE step.** -/
def approxCoarseProgram : ScoreProgram ι (ApproxCoarseResult P N M ι) :=
  (approxPrefixProgram P s h z sd).bind fun pr =>
    match pr with
    | .ready _ cache _ e1 _ =>
      (approxLoopProgram hN P s h mesh z cache.run.value sd e1 P.K 0 none).bind fun loop =>
        if loop.1 then
          (approxResidualProgram hN hNv s mesh z cache.run.value loop.2.1 P.a sd.residual).map
            fun res => ⟨pr, loop.2.2, loop.2.1, true, some res,
              approxAccepts res.statistic P.κres P.ε⟩
        else .done ⟨pr, loop.2.2, loop.2.1, false, none, false⟩
    | _ => .done ⟨pr, [], none, false, none, false⟩

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Proof denotation of the interpreted coarse step. -/
def approxCoarsePotential : ApproxCoarseResult P N M ι :=
  match approxPrefixPotential P s h z sd score with
  | .ready c0 cache c1 e1 mix =>
    let loop := approxLoopPotential hN P s h mesh score z cache.run.value sd e1 P.K 0 none
    if loop.1 then
      let res := approxResidualPotentialRecord hN hNv s mesh z cache.run.value loop.2.1 score P.a
        sd.residual
      ⟨.ready c0 cache c1 e1 mix, loop.2.2, loop.2.1, true, some res,
        approxAccepts res.statistic P.κres P.ε⟩
    else ⟨.ready c0 cache c1 e1 mix, loop.2.2, loop.2.1, false, none, false⟩
  | pr => ⟨pr, [], none, false, none, false⟩

/-- The raw events of the interpreted coarse step: the prefix, then only the reached rounds, then
the residual test if every round passed. -/
def approxCoarseEvents : List (ScoreEvent ι) :=
  approxPrefixEvents P s h z sd score ++
    match approxPrefixPotential P s h z sd score with
    | .ready _ cache _ e1 _ =>
      let loop := approxLoopPotential hN P s h mesh score z cache.run.value sd e1 P.K 0 none
      approxLoopEvents hN P s h mesh score z cache.run.value sd e1 P.K 0 none ++
        if loop.1 then
          approxResidualEvents hN hNv s mesh z cache.run.value loop.2.1 score P.a sd.residual
        else []
    | _ => []

/-- **Interpreted coarse local step.**  The result and the full raw trace are the proof denotations,
which read the draws of a stage only when it is reached. -/
theorem run_approxCoarseProgram (ha : 0 < P.a) :
    run score (approxCoarseProgram hN P hNv s h mesh z sd) =
      (approxCoarsePotential hN P hNv s h mesh z sd score,
        approxCoarseEvents hN P hNv s h mesh z sd score) := by
  unfold approxCoarseProgram
  rw [run_bind, run_approxPrefixProgram P s h z sd score ha]
  unfold approxCoarsePotential approxCoarseEvents
  generalize approxPrefixPotential P s h z sd score = pr
  cases pr with
  | startRejected c0 => rfl
  | eulerCovRejected c0 cache c1 => rfl
  | meanRejected c0 cache c1 e1 => rfl
  | mixedRejected c0 cache c1 e1 mix => rfl
  | ready c0 cache c1 e1 mix =>
    have hrun := run_approxLoopProgram hN P s h mesh score z cache.run.value sd e1 ha P.K 0 none
    simp only [run_bind, hrun]
    by_cases hl : (approxLoopPotential hN P s h mesh score z cache.run.value sd e1 P.K 0 none).1 = true
    · simp only [hl, ite_true, run_map, run_approxResidualProgram]
    · simp only [hl]
      simp [ScoreProgram.run]

/-! ### Counts -/

/-- The prescribed allowance of one coarse local step before the reverse SDE step: the prefix
`10 + 4 J_cov`, `K_Pic` rounds of at most `2 (M N + 1) + 2 M J (3 + 2 J_cov)` evaluations (the
Picard update and all auxiliary tests), and `2 (M N_val + 1)` validation estimates.  Here
`2 M J = approxAuxCount M N`. -/
def approxCoarseAllowance (P : ApproxStepParams) (N M : ℕ) : ℕ :=
  (10 + 4 * P.Jcov) +
    P.K * (2 * (M * N + 1) + approxAuxCount M N * (1 + 2 * P.Jcov + 2)) + 2 * (M * P.Nval + 1)

/-- **Allowance of the coarse step**: on every raw-reply path, at most
`approxCoarseAllowance P N M` score evaluations occur. -/
theorem approxCoarseProgram_atMost (hM : 0 < M) :
    CallsAtMost (approxCoarseAllowance P N M) (approxCoarseProgram hN P hNv s h mesh z sd) := by
  unfold approxCoarseProgram approxCoarseAllowance
  rw [show 10 + 4 * P.Jcov + P.K * (2 * (M * N + 1) + approxAuxCount M N * (1 + 2 * P.Jcov + 2)) +
      2 * (M * P.Nval + 1) = (10 + 4 * P.Jcov) + (P.K * (2 * (M * N + 1) +
      approxAuxCount M N * (1 + 2 * P.Jcov + 2)) + 2 * (M * P.Nval + 1)) by ring]
  refine CallsAtMost.bind (approxPrefixProgram_atMost P s h z sd) _ fun pr => ?_
  cases pr with
  | startRejected c0 => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | eulerCovRejected c0 cache c1 => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | meanRejected c0 cache c1 e1 => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | mixedRejected c0 cache c1 e1 mix => exact (CallsAtMost.done _ _).mono (Nat.zero_le _)
  | ready c0 cache c1 e1 mix =>
    refine CallsAtMost.bind (approxLoopProgram_atMost hN P s h mesh z cache.run.value sd e1 hM P.K 0
      none) _ fun loop => ?_
    split
    · have hres := approxResidualProgram_exactCalls hN hNv s mesh z cache.run.value loop.2.1 hM P.a
        sd.residual
      simp only [approxBranchCount] at hres
      exact (hres.map _).atMost
    · exact (CallsAtMost.done _ _).mono (Nat.zero_le _)

/-- The number of score evaluations of the stages recorded in a result. -/
def ApproxCoarseResult.count {P : ApproxStepParams} {N M : ℕ} (r : ApproxCoarseResult P N M ι) : ℕ :=
  r.prefixResult.count P.Jcov + (r.rounds.map approxRoundRecordCount).sum +
    (if r.residual.isSome then 2 * (M * P.Nval + 1) else 0)

variable (m : EuclideanSpace ℝ ι) (eulerEst : ApproxEstimateRecord ι)

theorem approxLoopEvents_length (ha : 0 < P.a) (hM : 0 < M) (n k₀ : ℕ)
    (previous : ApproxStored N M ι) :
    (approxLoopEvents hN P s h mesh score z m sd eulerEst n k₀ previous).length =
      ((approxLoopPotential hN P s h mesh score z m sd eulerEst n k₀ previous).2.2.map
        approxRoundRecordCount).sum := by
  have hr := run_replies score (approxLoopProgram hN P s h mesh z m sd eulerEst n k₀ previous)
  rw [run_approxLoopProgram hN P s h mesh score z m sd eulerEst ha] at hr
  exact (approxLoopProgram_replies_length hN P s h mesh z m sd eulerEst hM n k₀ previous hr).1

theorem approxLoopPotential_rounds (ha : 0 < P.a) (hM : 0 < M) (n k₀ : ℕ)
    (previous : ApproxStored N M ι) :
    (approxLoopPotential hN P s h mesh score z m sd eulerEst n k₀ previous).2.2.length ≤ n ∧
      ((approxLoopPotential hN P s h mesh score z m sd eulerEst n k₀ previous).1 = true →
        (approxLoopPotential hN P s h mesh score z m sd eulerEst n k₀ previous).2.2.length = n) := by
  have hr := run_replies score (approxLoopProgram hN P s h mesh z m sd eulerEst n k₀ previous)
  rw [run_approxLoopProgram hN P s h mesh score z m sd eulerEst ha] at hr
  exact (approxLoopProgram_replies_length hN P s h mesh z m sd eulerEst hM n k₀ previous hr).2

/-- **Exact evaluation count of the interpreted coarse step, including early rejection**: the
number of raw events is the sum of the counts of the stages that were reached (prefix stages,
reached rounds with their reached auxiliary tests, and the residual test only if every round
passed). -/
theorem approxCoarseEvents_length (ha : 0 < P.a) (hM : 0 < M) :
    (approxCoarseEvents hN P hNv s h mesh z sd score).length =
      (approxCoarsePotential hN P hNv s h mesh z sd score).count := by
  have hp := approxPrefixEvents_length P s h z sd score ha
  unfold approxCoarseEvents approxCoarsePotential
  generalize approxPrefixPotential P s h z sd score = pr at hp
  cases pr with
  | startRejected c0 => simpa [ApproxCoarseResult.count] using hp
  | eulerCovRejected c0 cache c1 => simpa [ApproxCoarseResult.count] using hp
  | meanRejected c0 cache c1 e1 => simpa [ApproxCoarseResult.count] using hp
  | mixedRejected c0 cache c1 e1 mix => simpa [ApproxCoarseResult.count] using hp
  | ready c0 cache c1 e1 mix =>
    have hl := approxLoopEvents_length hN P s h mesh z sd score cache.run.value e1 ha hM P.K 0 none
    by_cases hb : (approxLoopPotential hN P s h mesh score z cache.run.value sd e1 P.K 0 none).1 = true
    · have hres := approxResidualProgram_run_length hN hNv s mesh z cache.run.value
        (approxLoopPotential hN P s h mesh score z cache.run.value sd e1 P.K 0 none).2.1 score hM
        P.a sd.residual
      rw [run_approxResidualProgram] at hres
      simp only [hb, ite_true, List.length_append, hp, hl, ApproxCoarseResult.count,
        Option.isSome_some]
      have : (approxResidualEvents hN hNv s mesh z cache.run.value
          (approxLoopPotential hN P s h mesh score z cache.run.value sd e1 P.K 0 none).2.1 score
          P.a sd.residual).length = 2 * (M * P.Nval + 1) := hres
      simp [this, ApproxPrefixResult.count]
      omega
    · simp [hb, List.length_append, hp, hl, ApproxCoarseResult.count, ApproxPrefixResult.count]

end SqrtDiffusion.Algorithm.Execution
