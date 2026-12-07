import SqrtDiffusion.Algorithm.Execution.ApproxAuxSemantics
import SqrtDiffusion.Algorithm.Execution.ApproxResidualProgram

/-! # The coarse and fine local steps with approximate scores (Algorithms `approximate-coarse-step`
and `approximate-fine-step`)

The coarse step, up to but excluding the reverse SDE step, is executed in the order of the
manuscript, returning `Fail` (here: the rejecting stage) as soon as a test rejects:

1. the covariance test at `(s, z)`;
2. the cached estimate `m̂_s^cache` (coarse estimate at `(s, z)`);
3. at the Euler look-ahead point `(u₊, Z^E(u₊))`, `u₊ = s + 3h`: the covariance test, then the
   mean displacement test on the stored coarse estimate `m̂^est(Z^E(u₊))`;
4. the mixed-time Jeffreys test;
5. for `k = 0, …, K_Pic - 1`: the Picard update (all nodal estimates), then all `2 M J` auxiliary
   points in order, each with its covariance test and equal-time Jeffreys test;
6. residual validation of `Z^P = Z^{[K_Pic]}`.

The fine step (`approxFineStepProgram`) computes the cache and `K_Pic` rounds with the fine branch
(one score evaluation per estimate) and runs no test.  Neither step contains the reverse SDE step.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### Draws -/

/-- All Gaussian draws that one coarse local step may read.  Each is read only if the stage that
uses it is reached. -/
structure ApproxCoarseSeeds (P : ApproxStepParams) (N M : ℕ) (ι : Type u) [Fintype ι] where
  startCov : EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  cache : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  eulerCov : EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  eulerEst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  mixed : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  rounds : ℕ → Fin M → Fin (N + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  auxCov : ℕ → ApproxAuxIndex M N →
    EuclideanSpace ℝ ι × (Fin P.Jcov → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  auxEst : ℕ → ApproxAuxIndex M N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  residual : Fin M → Fin (P.Nval + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι

/-! ### The prefix: tests at the starting and Euler look-ahead points -/

/-- The data computed so far; `ready` is not a local sample. -/
inductive ApproxPrefixResult (J : ℕ) (ι : Type u) [Fintype ι] where
  | startRejected (c0 : ApproxCovarianceRecord J ι)
  | eulerCovRejected (c0 : ApproxCovarianceRecord J ι) (cache : ApproxEstimateRecord ι)
      (c1 : ApproxCovarianceRecord J ι)
  | meanRejected (c0 : ApproxCovarianceRecord J ι) (cache : ApproxEstimateRecord ι)
      (c1 : ApproxCovarianceRecord J ι) (e1 : ApproxEstimateRecord ι)
  | mixedRejected (c0 : ApproxCovarianceRecord J ι) (cache : ApproxEstimateRecord ι)
      (c1 : ApproxCovarianceRecord J ι) (e1 : ApproxEstimateRecord ι) (mix : ApproxMixedRecord ι)
  | ready (c0 : ApproxCovarianceRecord J ι) (cache : ApproxEstimateRecord ι)
      (c1 : ApproxCovarianceRecord J ι) (e1 : ApproxEstimateRecord ι) (mix : ApproxMixedRecord ι)

namespace ApproxPrefixResult
variable {J : ℕ}

def isReady : ApproxPrefixResult J ι → Bool
  | .ready .. => true
  | _ => false

/-- Score evaluations of the prefix, as a function of the rejecting stage. -/
def count (J : ℕ) : ApproxPrefixResult J ι → ℕ
  | .startRejected _ => 1 + 2 * J
  | .eulerCovRejected .. => (1 + 2 * J) + 2 + (1 + 2 * J)
  | .meanRejected .. => (1 + 2 * J) + 2 + (1 + 2 * J) + 2
  | .mixedRejected .. => (1 + 2 * J) + 2 + (1 + 2 * J) + 2 + 4
  | .ready .. => (1 + 2 * J) + 2 + (1 + 2 * J) + 2 + 4

end ApproxPrefixResult

variable {N M : ℕ} (P : ApproxStepParams) (s h : ℝ) (z : EuclideanSpace ℝ ι)
  (sd : ApproxCoarseSeeds P N M ι)

/-- Stages 3 and 4 after the cache `cache` is known. -/
def approxPrefixAfterCache (c0 : ApproxCovarianceRecord P.Jcov ι) (cache : ApproxEstimateRecord ι) :
    ScoreProgram ι (ApproxPrefixResult P.Jcov ι) :=
  (approxCovarianceRecordProgram (s + 3 * h) P.a
      (Tests.cachedEulerPoint z cache.run.value (Real.exp (3 * h))) P.Jcov sd.eulerCov).bind fun c1 =>
    if approxAccepts c1.run.statistic P.κcov P.L then
      (approxEstimateRecordProgram .coarse (s + 3 * h) P.a
          (Tests.cachedEulerPoint z cache.run.value (Real.exp (3 * h))) sd.eulerEst).bind fun e1 =>
        if approxAccepts (approxMeanDisplacement (Real.exp (3 * h)) cache.run.value e1)
            P.κmd (Real.sqrt P.L) then
          (approxMixedProgram s z cache.run.value (Real.exp (3 * h)) P.a sd.mixed).map fun mix =>
            if approxAccepts mix.statistic P.κmix P.ℓmix then .ready c0 cache c1 e1 mix
            else .mixedRejected c0 cache c1 e1 mix
        else .done (.meanRejected c0 cache c1 e1)
    else .done (.eulerCovRejected c0 cache c1)

/-- The covariance test at the starting point, the cached estimate, then the Euler look-ahead
tests and the mixed-time test, with immediate rejection. -/
def approxPrefixProgram : ScoreProgram ι (ApproxPrefixResult P.Jcov ι) :=
  (approxCovarianceRecordProgram s P.a z P.Jcov sd.startCov).bind fun c0 =>
    if approxAccepts c0.run.statistic P.κcov P.L then
      (approxEstimateRecordProgram .coarse s P.a z sd.cache).bind fun cache =>
        approxPrefixAfterCache P s h z sd c0 cache
    else .done (.startRejected c0)

theorem approxPrefixAfterCache_atMost (c0 : ApproxCovarianceRecord P.Jcov ι)
    (cache : ApproxEstimateRecord ι) :
    CallsAtMost ((1 + 2 * P.Jcov) + (2 + 4)) (approxPrefixAfterCache P s h z sd c0 cache) := by
  have hc := approxCovarianceRecordProgram_exactCalls (s + 3 * h) P.a
    (Tests.cachedEulerPoint z cache.run.value (Real.exp (3 * h))) P.Jcov sd.eulerCov
  have he := approxEstimateRecordProgram_exactCalls .coarse (s + 3 * h) P.a
    (Tests.cachedEulerPoint z cache.run.value (Real.exp (3 * h))) sd.eulerEst
  have hm := approxMixedProgram_exactCalls s z cache.run.value (Real.exp (3 * h)) P.a sd.mixed
  unfold approxPrefixAfterCache
  refine CallsAtMost.bind hc.atMost _ fun c1 => ?_
  split
  · have h2 : approxBranchCount Oracle.EstimateBranch.coarse + 4 = 2 + 4 := rfl
    rw [← h2]
    refine CallsAtMost.bind he.atMost _ fun e1 => ?_
    split
    · exact (hm.map _).atMost
    · exact .done _ _
  · exact .done _ _

theorem approxPrefixProgram_atMost :
    CallsAtMost (10 + 4 * P.Jcov) (approxPrefixProgram P s h z sd) := by
  have hc := approxCovarianceRecordProgram_exactCalls s P.a z P.Jcov sd.startCov
  have he := approxEstimateRecordProgram_exactCalls .coarse s P.a z sd.cache
  unfold approxPrefixProgram
  have hn : 10 + 4 * P.Jcov = (1 + 2 * P.Jcov) + (approxBranchCount Oracle.EstimateBranch.coarse +
      ((1 + 2 * P.Jcov) + (2 + 4))) := by simp [approxBranchCount]; ring
  rw [hn]
  refine CallsAtMost.bind hc.atMost _ fun c0 => ?_
  split
  · exact CallsAtMost.bind he.atMost _ fun cache => approxPrefixAfterCache_atMost P s h z sd c0 cache
  · exact .done _ _

/-! ### Interpreted prefix -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The raw events of a covariance record: the anchor, then the probes in `Fin` order. -/
def approxCovarianceEvents (u a : ℝ) (x : E) (J : ℕ) (g : E × (Fin J → E × E)) :
    List (ScoreEvent ι) :=
  scoreEvent score (approxAnchorEvaluation u a x g.1) ::
    approxProbeEvents u a x score
      (Oracle.queryScale a • (approxAnchorEvaluation u a x g.1).evaluate score) J g.2

/-- The covariance record of the interpreted covariance test. -/
def approxCovarianceRecordOf (u a : ℝ) (x : E) (J : ℕ) (g : E × (Fin J → E × E)) :
    ApproxCovarianceRecord J ι :=
  ⟨u, x, g, Tests.runCovariance (Oracle.normalizedField score) u a x g.1 J g.2⟩

/-- The estimate record of the interpreted estimate. -/
def approxEstimateRecordOf (branch : Oracle.EstimateBranch) (u a : ℝ) (x : E) (g : E × E) :
    ApproxEstimateRecord ι :=
  ⟨u, x, g, Oracle.runEstimate branch (Oracle.normalizedField score) u a x g.1 g.2⟩

def approxEstimateEvents (branch : Oracle.EstimateBranch) (u a : ℝ) (x : E) (g : E × E) :
    List (ScoreEvent ι) :=
  (Oracle.runEstimate branch (Oracle.normalizedField score) u a x g.1 g.2).evaluations.map
    (scoreEvent score)

/-- The mixed-time record of the interpreted test. -/
def approxMixedRecordOf (s : ℝ) (z cache : E) (v a : ℝ) (g : E × E) : ApproxMixedRecord ι :=
  ⟨g, ((approxMixedEvaluation s z cache 1 a g.1).evaluate score,
        (approxMixedEvaluation s z cache 1 a (-g.1)).evaluate score),
    ((approxMixedEvaluation s z cache v a g.2).evaluate score,
        (approxMixedEvaluation s z cache v a (-g.2)).evaluate score),
    Tests.approximateMixedTimeComponent (Oracle.normalizedField score) s z cache 1 a g.1,
    Tests.approximateMixedTimeComponent (Oracle.normalizedField score) s z cache v a g.2,
    Tests.approximateMixedTimeStatistic (Oracle.normalizedField score) s z cache v a g,
    [approxMixedEvaluation s z cache 1 a g.1, approxMixedEvaluation s z cache 1 a (-g.1),
     approxMixedEvaluation s z cache v a g.2, approxMixedEvaluation s z cache v a (-g.2)]⟩

theorem run_approxMixedProgram (s : ℝ) (z cache : E) (v a : ℝ) (g : E × E) :
    run score (approxMixedProgram s z cache v a g) =
      (approxMixedRecordOf score s z cache v a g,
        [scoreEvent score (approxMixedEvaluation s z cache 1 a g.1),
         scoreEvent score (approxMixedEvaluation s z cache 1 a (-g.1)),
         scoreEvent score (approxMixedEvaluation s z cache v a g.2),
         scoreEvent score (approxMixedEvaluation s z cache v a (-g.2))]) := by
  simp only [approxMixedProgram, run_bind, run_map, run_approxMixedPairProgram]
  rfl

theorem run_approxCovarianceRecordProgram' (ha : 0 < P.a) (u : ℝ) (x : E)
    (g : E × (Fin P.Jcov → E × E)) :
    run score (approxCovarianceRecordProgram u P.a x P.Jcov g) =
      (approxCovarianceRecordOf score u P.a x P.Jcov g,
        approxCovarianceEvents score u P.a x P.Jcov g) :=
  run_approxCovarianceRecordProgram score u P.a ha x P.Jcov g

theorem run_approxEstimateRecordProgram' (branch : Oracle.EstimateBranch) (u : ℝ) (x : E)
    (g : E × E) :
    run score (approxEstimateRecordProgram branch u P.a x g) =
      (approxEstimateRecordOf score branch u P.a x g,
        approxEstimateEvents score branch u P.a x g) :=
  run_approxEstimateRecordProgram score branch u P.a x g

/-- Proof denotation of the interpreted prefix. -/
def approxPrefixPotential : ApproxPrefixResult P.Jcov ι :=
  let c0 := approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov
  if approxAccepts c0.run.statistic P.κcov P.L then
    let cache := approxEstimateRecordOf score .coarse s P.a z sd.cache
    let zE := Tests.cachedEulerPoint z cache.run.value (Real.exp (3 * h))
    let c1 := approxCovarianceRecordOf score (s + 3 * h) P.a zE P.Jcov sd.eulerCov
    if approxAccepts c1.run.statistic P.κcov P.L then
      let e1 := approxEstimateRecordOf score .coarse (s + 3 * h) P.a zE sd.eulerEst
      if approxAccepts (approxMeanDisplacement (Real.exp (3 * h)) cache.run.value e1)
          P.κmd (Real.sqrt P.L) then
        let mix := approxMixedRecordOf score s z cache.run.value (Real.exp (3 * h)) P.a sd.mixed
        if approxAccepts mix.statistic P.κmix P.ℓmix then .ready c0 cache c1 e1 mix
        else .mixedRejected c0 cache c1 e1 mix
      else .meanRejected c0 cache c1 e1
    else .eulerCovRejected c0 cache c1
  else .startRejected c0

/-- The raw events of the interpreted prefix: only the reached stages. -/
def approxPrefixEvents : List (ScoreEvent ι) :=
  let c0 := approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov
  approxCovarianceEvents score s P.a z P.Jcov sd.startCov ++
    if approxAccepts c0.run.statistic P.κcov P.L then
      let cache := approxEstimateRecordOf score .coarse s P.a z sd.cache
      let zE := Tests.cachedEulerPoint z cache.run.value (Real.exp (3 * h))
      let c1 := approxCovarianceRecordOf score (s + 3 * h) P.a zE P.Jcov sd.eulerCov
      approxEstimateEvents score .coarse s P.a z sd.cache ++
        (approxCovarianceEvents score (s + 3 * h) P.a zE P.Jcov sd.eulerCov ++
          if approxAccepts c1.run.statistic P.κcov P.L then
            let e1 := approxEstimateRecordOf score .coarse (s + 3 * h) P.a zE sd.eulerEst
            approxEstimateEvents score .coarse (s + 3 * h) P.a zE sd.eulerEst ++
              if approxAccepts (approxMeanDisplacement (Real.exp (3 * h)) cache.run.value e1)
                  P.κmd (Real.sqrt P.L) then
                [scoreEvent score (approxMixedEvaluation s z cache.run.value 1 P.a sd.mixed.1),
                 scoreEvent score (approxMixedEvaluation s z cache.run.value 1 P.a (-sd.mixed.1)),
                 scoreEvent score (approxMixedEvaluation s z cache.run.value (Real.exp (3 * h)) P.a
                   sd.mixed.2),
                 scoreEvent score (approxMixedEvaluation s z cache.run.value (Real.exp (3 * h)) P.a
                   (-sd.mixed.2))]
              else []
          else [])
    else []

/-- **Interpreted prefix with immediate rejection.**  The result is the potential record of the
reached stages; a rejection at a stage leaves the later draws unread. -/
theorem run_approxPrefixProgram (ha : 0 < P.a) :
    run score (approxPrefixProgram P s h z sd) =
      (approxPrefixPotential P s h z sd score, approxPrefixEvents P s h z sd score) := by
  unfold approxPrefixProgram
  simp only [run_bind, run_approxCovarianceRecordProgram' P score ha]
  by_cases h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κcov P.L = true
  · simp only [h0, ite_true, run_bind, run_approxEstimateRecordProgram' P score]
    unfold approxPrefixAfterCache
    simp only [run_bind, run_approxCovarianceRecordProgram' P score ha]
    by_cases h1 : approxAccepts (approxCovarianceRecordOf score (s + 3 * h) P.a
        (Tests.cachedEulerPoint z (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
          (Real.exp (3 * h))) P.Jcov sd.eulerCov).run.statistic P.κcov P.L = true
    · simp only [h1, ite_true, run_bind, run_approxEstimateRecordProgram' P score]
      by_cases h2 : approxAccepts (approxMeanDisplacement (Real.exp (3 * h))
          (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
          (approxEstimateRecordOf score .coarse (s + 3 * h) P.a
            (Tests.cachedEulerPoint z (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
              (Real.exp (3 * h))) sd.eulerEst)) P.κmd (Real.sqrt P.L) = true
      · simp only [h2, ite_true, run_map, run_approxMixedProgram]
        by_cases h3 : approxAccepts (approxMixedRecordOf score s z
            (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value (Real.exp (3 * h)) P.a
            sd.mixed).statistic P.κmix P.ℓmix = true
        · simp [approxPrefixPotential, approxPrefixEvents, h0, h1, h2, h3]
        · simp [approxPrefixPotential, approxPrefixEvents, h0, h1, h2, h3]
      · simp [ScoreProgram.run, approxPrefixPotential, approxPrefixEvents, h0, h1, h2]
    · simp [ScoreProgram.run, approxPrefixPotential, approxPrefixEvents, h0, h1]
  · simp [ScoreProgram.run, approxPrefixPotential, approxPrefixEvents, h0]

theorem approxCovarianceEvents_length (ha : 0 < P.a) (u : ℝ) (x : E)
    (g : E × (Fin P.Jcov → E × E)) :
    (approxCovarianceEvents score u P.a x P.Jcov g).length = 1 + 2 * P.Jcov := by
  have h1 := approxCovariance_run_length u P.a x score g.1 P.Jcov g.2
  rw [run_approxCovarianceProgram u P.a x score ha g.1 P.Jcov g.2] at h1
  exact h1

theorem approxEstimateEvents_length (branch : Oracle.EstimateBranch) (u : ℝ) (x : E)
    (g : E × E) : (approxEstimateEvents score branch u P.a x g).length = approxBranchCount branch := by
  unfold approxEstimateEvents
  cases branch
  · simp [approxBranchCount, Oracle.runEstimate_fine_count]
  · simp [approxBranchCount, Oracle.runEstimate_coarse_count]

/-- **Exact evaluation count of the interpreted prefix, including early rejection**: the number
of raw events is the count of the stage that returned. -/
theorem approxPrefixEvents_length (ha : 0 < P.a) :
    (approxPrefixEvents P s h z sd score).length =
      (approxPrefixPotential P s h z sd score).count P.Jcov := by
  have hc := fun u x g => approxCovarianceEvents_length P score ha u x g
  have he := fun branch u x g => approxEstimateEvents_length P score branch u x g
  unfold approxPrefixEvents approxPrefixPotential
  by_cases h0 : approxAccepts (approxCovarianceRecordOf score s P.a z P.Jcov sd.startCov).run.statistic
      P.κcov P.L = true
  · by_cases h1 : approxAccepts (approxCovarianceRecordOf score (s + 3 * h) P.a
        (Tests.cachedEulerPoint z (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
          (Real.exp (3 * h))) P.Jcov sd.eulerCov).run.statistic P.κcov P.L = true
    · by_cases h2 : approxAccepts (approxMeanDisplacement (Real.exp (3 * h))
          (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
          (approxEstimateRecordOf score .coarse (s + 3 * h) P.a
            (Tests.cachedEulerPoint z (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value
              (Real.exp (3 * h))) sd.eulerEst)) P.κmd (Real.sqrt P.L) = true
      · by_cases h3 : approxAccepts (approxMixedRecordOf score s z
            (approxEstimateRecordOf score .coarse s P.a z sd.cache).run.value (Real.exp (3 * h)) P.a
            sd.mixed).statistic P.κmix P.ℓmix = true
        · simp [h0, h1, h2, h3, hc, he, ApproxPrefixResult.count, approxBranchCount]
          omega
        · simp [h0, h1, h2, h3, hc, he, ApproxPrefixResult.count, approxBranchCount]
          omega
      · simp [h0, h1, h2, hc, he, ApproxPrefixResult.count, approxBranchCount]
        omega
    · simp [h0, h1, hc, he, ApproxPrefixResult.count, approxBranchCount]
      omega
  · simp [h0, hc, ApproxPrefixResult.count]

end SqrtDiffusion.Algorithm.Execution
