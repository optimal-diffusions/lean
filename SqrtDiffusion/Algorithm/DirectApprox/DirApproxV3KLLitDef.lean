import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLRawAddressCoarse
import SqrtDiffusion.Algorithm.Execution.KLArraysExecuted
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLitRetained

/-!
# The literal predictor exception: definition (slice C, part 1)

`docs/upper/full-coverage-20261020/LITERAL-EVENT-SIGNATURES.md`, section 2.  Manuscript: `top_down_proof.tex`, lines 1060-1085
(`prop:certificate`, `cor:first-exception`).

The literal first exception of a coarse step is the union of

* the starting failure `dirKLMsStartFail` (the exceptional event of localization, P1),
* the exceptional events of randomization `dirKLMsRandomization` (kept as in `DirApproxV3KLFirstExcDef`),
* the raw-call failure `dirKLLitRawFail`: an executed event of the returned trace of the coarse step (the cache included) whose
  normalized error exceeds the single uniform threshold `θ = c_cov √a_h L_h` (`dirKLLitThreshold`), and
* the individual-replica failure `dirKLLitReplicaFail`: the arrays of the starting run and of the Euler runs were executed and some
  forward KL replica, computed from the stored raw replies, differs by more than `c_rep/𝔏₂` from the same replica with exact means at
  the same realized query points and cache.

The boundary step keeps its own threshold `E_b` (`bndEx`, not touched).  `c_rep` is a parameter of the definition.  The deterministic
inclusion of the old exception needs `c_rep ≤ dirKLRepConst`; only `0 < c_rep` is needed for probability.

* `dirKLLitReplicaFail_eq_addr`: the replica failure of the run equals the address form `dirKLLitReplicaAddr` of slice D;
* `dirKLLitException_eq_addr`: the literal exception equals the union of the address events (`dirKLLitAddrFail` at the uniform threshold).
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram DirApproxSchedData
universe u

section Events

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

/-- **Individual-replica failure of the run** (`lem:forward-kl-test`, decision D2 option A): the arrays of the starting run and of the Euler runs were executed
(`prefixKLArraysExecuted`) and some replica `Ŝ_{KL,i}`, computed from the stored raw replies of the executed prefix, differs by more than `c_rep/𝔏₂` from the same
replica with exact means at the same realized query points and cache. -/
def dirKLLitReplicaFail (c_rep : ℝ) :
    Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  {q | prefixKLArrayFailure prior (schedParams S h) s h q.1 (c_rep / S.L2)
    (ScoreProgram.run score (dirApproxV3KLPrefixProgram (schedParams S h) s h q.1 (dirApproxV3KLToSeeds q.2))).1}

/-- **The literal first exception of a coarse step** (`top_down_proof.tex`, lines 1060-1085): the failure of the starting posterior moment bound, an exceptional event of
randomization, a raw failure of an executed score evaluation at the uniform threshold `c_cov √a_h L_h` (the cache included), or an individual replica failure at tolerance
`c_rep/𝔏₂`. -/
def dirKLLitException (c_rep : ℝ) :
    Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :=
  dirKLMsStartFail S h prior score s ∪ dirKLMsRandomization S h prior score s ∪
    dirKLLitRawFail S h prior score s ∪ dirKLLitReplicaFail S h prior score s c_rep

variable {S h prior score s}

/-- **The replica failure of the run is the replica failure at the addresses** (the exact replica depends only on the starting point, the cache and the Gaussian array of
the history, so it is evaluated at `(q.1, (dirApproxV3KLToSeeds q.2).gauss)`; the executed arrays are the reach of the last Euler slot). -/
theorem dirKLLitReplicaFail_eq_addr (c_rep : ℝ) :
    dirKLLitReplicaFail S h prior score s c_rep = dirKLLitReplicaAddr S h prior score s c_rep := by
  ext q
  have ha : 0 < (schedParams S h).a := S.prec_pos h
  have hJ := schedParams_two_le_J S h
  show prefixKLArrayFailure prior (schedParams S h) s h q.1 (c_rep / S.L2)
    (ScoreProgram.run score (dirApproxV3KLPrefixProgram (schedParams S h) s h q.1 (dirApproxV3KLToSeeds q.2))).1 ↔ _
  rw [prefixKLArrayFailure_run_iff prior (schedParams S h) s h q.1 (dirApproxV3KLToSeeds q.2) score ha,
    prefixKLArraysExecuted_run_iff_decision (schedParams S h) s h q.1 (dirApproxV3KLToSeeds q.2) score ha hJ]
  refine and_congr ?_ Iff.rfl
  show _ ↔ q ∈ dirApproxV3KLReach (schedParams S h) hJ s h score (.eulerCov (Fin.last (schedParams S h).J))
  rw [dirKL_reach_eulerCov_iff]
  refine and_congr Iff.rfl (forall_congr' fun l => ?_)
  constructor
  · intro hl hlt
    exact hl (Fin.ne_of_lt hlt)
  · intro hl hne
    exact hl (lt_of_le_of_ne (Fin.le_last l) hne)

/-- Membership in the literal exception. -/
theorem mem_dirKLLitException_iff (c_rep : ℝ) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι) :
    q ∈ dirKLLitException S h prior score s c_rep ↔
      q ∈ dirKLMsStartFail S h prior score s ∨ q ∈ dirKLMsRandomization S h prior score s ∨
        q ∈ dirKLLitRawFail S h prior score s ∨ q ∈ dirKLLitReplicaFail S h prior score s c_rep := by
  simp only [dirKLLitException, mem_union]
  tauto

/-- **The literal exception as a union of address events**: the starting failure, the randomization, a reached evaluation with error above the uniform threshold
`c_cov √a_h L_h`, or a replica failure at the address of the last Euler slot. -/
theorem dirKLLitException_eq_addr (c_rep : ℝ) :
    dirKLLitException S h prior score s c_rep =
      dirKLMsStartFail S h prior score s ∪ dirKLMsRandomization S h prior score s ∪
        dirKLLitAddrFail S h prior score s (S.X.cCov * Real.sqrt (S.prec h) * S.tol h) ∪
        dirKLLitReplicaAddr S h prior score s c_rep := by
  have ha : 0 < S.prec h := S.prec_pos h
  unfold dirKLLitException
  rw [dirKLLitReplicaFail_eq_addr, dirKLLitRawFail_eq_iUnion ha]
  rfl

/-- A smaller replica tolerance gives a larger literal exception. -/
theorem dirKLLitException_mono {c c' : ℝ} (hc : c ≤ c') :
    dirKLLitException S h prior score s c' ⊆ dirKLLitException S h prior score s c := by
  intro q hq
  rcases (mem_dirKLLitException_iff c' q).1 hq with h1 | h1 | h1 | h1
  · exact (mem_dirKLLitException_iff c q).2 (Or.inl h1)
  · exact (mem_dirKLLitException_iff c q).2 (Or.inr (Or.inl h1))
  · exact (mem_dirKLLitException_iff c q).2 (Or.inr (Or.inr (Or.inl h1)))
  · rw [dirKLLitReplicaFail_eq_addr] at h1
    refine (mem_dirKLLitException_iff c q).2 (Or.inr (Or.inr (Or.inr ?_)))
    rw [dirKLLitReplicaFail_eq_addr]
    exact dirKLLitReplicaAddr_anti hc h1

end Events

end SqrtDiffusion.Algorithm.DirectApprox
