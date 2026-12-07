import SqrtDiffusion.Algorithm.Execution.ApproxNoninterference

/-! # Hand-off of the executed approximate-score step to the propagation induction

The later induction (nominal-point laws, query-distribution control, posterior certificates
propagated round by round) reads from the execution record: the nominal points actually reached
with their returned estimates, the tests that passed or failed, and the estimate errors.  This
file only *defines* these data and the earlier-only good event on them, by the pattern of
`CoarseTrajectoryGoodPrefix`; no probability or propagation statement is proved here.

* `ApproxNominalPoint`: a nominal point `(u, x)` with the returned posterior mean estimate.
* `approxRoundsNominals`, `ApproxCoarseResult.nominalPoints`: every nominal point at which the
  executed step computed a posterior mean estimate (cache, Euler look-ahead, Picard nodes of each
  reached round, estimates at reached auxiliary points, validation nodes), in execution order.
* `ApproxStage`, `ApproxCoarseResult.rejectingStage`: which test rejected.
* `ApproxEstimatesAccurate`: estimate errors against a reference mean field `mref`
  (the exact posterior mean `Channel.posteriorMean prior` in the application).
* `ApproxGoodPrefix`: ready prefix, the first `m` rounds with all their auxiliary tests accepted,
  and every nominal estimate computed so far within the allowance `ε` (earlier-only).
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A nominal point `(time, point)` and the returned posterior mean estimate there. -/
structure ApproxNominalPoint (ι : Type u) where
  time : ℝ
  point : EuclideanSpace ℝ ι
  estimate : EuclideanSpace ℝ ι

variable {N M : ℕ} (hN : 0 < N) {P : ApproxStepParams} (s h : ℝ) (mesh : Fin (M + 1) → ℝ)
  (z m : EuclideanSpace ℝ ι)

/-- The nominal points of one Picard update, each shared endpoint once: node time, the point
`Z^{[k]}(u_{ι,j})` of the previous iterate, and the estimate `data + e^{u-s} m̂_s^cache`. -/
def approxPicardNominals (previous : ApproxStored N M ι) (d : Fin M → Fin (N + 1) → E) :
    List (ApproxNominalPoint ι) :=
  (List.finRange M).flatMap fun i => (List.finRange (N + 1)).filterMap fun j =>
    if i.val ≠ 0 ∧ j.val = 0 then none else
      some ⟨retainedNode hN mesh i j,
        approxStoredEval hN s mesh z m previous (retainedNode hN mesh i j),
        d i j + retainedCachedMean s m (retainedNode hN mesh i j)⟩

/-- The estimates at the reached auxiliary points (those whose covariance test accepted). -/
def approxAuxNominals {J : ℕ} (block : List (ApproxAuxRecord J N M ι)) :
    List (ApproxNominalPoint ι) :=
  block.filterMap fun r => r.est.map fun e => ⟨e.time, e.point, e.run.value⟩

/-- The nominal points of the reached rounds, in order; `previous` is the stored curve before the
first listed round. -/
def approxRoundsNominals {J : ℕ} :
    List (ApproxRoundRecord J N M ι) → ApproxStored N M ι → List (ApproxNominalPoint ι)
  | [], _ => []
  | (d, block) :: rest, previous =>
    approxPicardNominals hN s mesh z m previous d ++ approxAuxNominals block.2 ++
      approxRoundsNominals rest (some d)

/-- The nominal points of the residual test: validation nodes `u_j` of each subinterval (a shared
endpoint once), the candidate `Z^P(u_j)` there, and the returned estimate. -/
def approxValidationNominals {Nv : ℕ} (hNv : 0 < Nv) (stored : ApproxStored N M ι)
    (mhat : Fin M → Fin (Nv + 1) → E) : List (ApproxNominalPoint ι) :=
  (List.finRange M).flatMap fun i => (List.finRange (Nv + 1)).filterMap fun j =>
    if i.val ≠ 0 ∧ j.val = 0 then none else
      some ⟨retainedNode hNv mesh i j,
        approxStoredEval hN s mesh z m stored (retainedNode hNv mesh i j), mhat i j⟩

/-- Every nominal point at which the coarse step computed an estimate, in execution order: the
cached estimate at `(s, z)`, the Euler look-ahead estimate, the Picard nodes and reached auxiliary
estimates of each reached round, and the validation nodes if the residual test ran. -/
def ApproxCoarseResult.nominalPoints (hNv : 0 < P.Nval) (r : ApproxCoarseResult P N M ι) :
    List (ApproxNominalPoint ι) :=
  match r.prefixResult with
  | .startRejected _ => []
  | .eulerCovRejected _ cache _ => [⟨cache.time, cache.point, cache.run.value⟩]
  | .meanRejected _ cache _ e1 =>
    [⟨cache.time, cache.point, cache.run.value⟩, ⟨e1.time, e1.point, e1.run.value⟩]
  | .mixedRejected _ cache _ e1 _ =>
    [⟨cache.time, cache.point, cache.run.value⟩, ⟨e1.time, e1.point, e1.run.value⟩]
  | .ready _ cache _ e1 _ =>
    [⟨cache.time, cache.point, cache.run.value⟩, ⟨e1.time, e1.point, e1.run.value⟩] ++
      approxRoundsNominals hN s mesh z cache.run.value r.rounds none ++
      (match r.residual with
       | some res => approxValidationNominals hN s mesh z cache.run.value hNv r.stored res.mhat
       | none => [])

/-- The tests of the coarse step, in order. -/
inductive ApproxStage
  | startCovariance
  | eulerCovariance
  | meanDisplacement
  | mixedTime
  | auxCovariance
  | equalTime
  | residual
  deriving DecidableEq

/-- The test that rejected, or `none` if the step accepted. -/
def ApproxCoarseResult.rejectingStage (r : ApproxCoarseResult P N M ι) : Option ApproxStage :=
  match r.prefixResult with
  | .startRejected _ => some .startCovariance
  | .eulerCovRejected .. => some .eulerCovariance
  | .meanRejected .. => some .meanDisplacement
  | .mixedRejected .. => some .mixedTime
  | .ready .. =>
    if r.loopPassed then (if r.accepted then none else some .residual)
    else
      match r.rounds.getLast? with
      | some (_, block) =>
        match block.2.getLast? with
        | some a =>
          if approxAccepts a.cov.run.statistic P.κcov P.L then some .equalTime
          else some .auxCovariance
        | none => none
      | none => none

/-- Estimate errors against a reference mean field `mref` (in the application the exact posterior
mean `Channel.posteriorMean prior`): every listed estimate is within `ε`. -/
def ApproxEstimatesAccurate (mref : ℝ → E → E) (ε : ℝ) (nominals : List (ApproxNominalPoint ι)) :
    Prop :=
  ∀ q ∈ nominals, ‖q.estimate - mref q.time q.point‖ ≤ ε

theorem ApproxEstimatesAccurate.mono {mref : ℝ → E → E} {ε ε' : ℝ}
    {nominals nominals' : List (ApproxNominalPoint ι)} (hε : ε ≤ ε')
    (hn : ∀ q ∈ nominals', q ∈ nominals) (hacc : ApproxEstimatesAccurate mref ε nominals) :
    ApproxEstimatesAccurate mref ε' nominals' :=
  fun q hq => (hacc q (hn q hq)).trans hε

/-- **Earlier-only good prefix** (by the pattern of `CoarseTrajectoryGoodPrefix`): the prefix
tests accepted, the first `k` rounds are present with all their auxiliary tests accepted, and every
estimate computed in the prefix and in those rounds is within `ε` of the reference mean field.  No
statement about later rounds, the residual test or the reverse SDE step is made. -/
def ApproxGoodPrefix (mref : ℝ → E → E) (ε : ℝ) (k : ℕ) (r : ApproxCoarseResult P N M ι) : Prop :=
  match r.prefixResult with
  | .ready _ cache _ e1 _ =>
    ‖cache.run.value - mref cache.time cache.point‖ ≤ ε ∧
    ‖e1.run.value - mref e1.time e1.point‖ ≤ ε ∧
    k ≤ r.rounds.length ∧
    ApproxEstimatesAccurate mref ε
      (approxRoundsNominals hN s mesh z cache.run.value (r.rounds.take k) none) ∧
    ∀ j, j < k → ∀ hj' : j < r.rounds.length, (r.rounds.get ⟨j, hj'⟩).2.1 = true
  | _ => False

theorem ApproxGoodPrefix.ready {mref : ℝ → E → E} {ε : ℝ} {k : ℕ}
    {r : ApproxCoarseResult P N M ι} (hg : ApproxGoodPrefix hN s mesh z mref ε k r) :
    r.prefixResult.isReady = true := by
  unfold ApproxGoodPrefix at hg
  cases hr : r.prefixResult <;> simp_all [ApproxPrefixResult.isReady]

end SqrtDiffusion.Algorithm.Execution
