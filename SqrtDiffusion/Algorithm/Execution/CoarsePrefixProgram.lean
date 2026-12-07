import SqrtDiffusion.Algorithm.Execution.ExactMomentProgram
import SqrtDiffusion.Tests.ExactMixedTime
import SqrtDiffusion.Predictor.DirectUpdate

/-! # The actual first three coarse tests, with immediate rejection -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Only already computed data are retained. Ready is not a local sample. -/
inductive CoarsePrefixResult (N : ℕ) (ι : Type u) where
  | startRejected (cache : EuclideanSpace ℝ ι) (baseline : Tests.ExactMomentRun (ι := ι) N)
  | lookaheadRejected (cache : EuclideanSpace ℝ ι)
      (baseline lookahead : Tests.ExactMomentRun (ι := ι) N)
  | mixedRejected (cache : EuclideanSpace ℝ ι)
      (baseline lookahead : Tests.ExactMomentRun (ι := ι) N) (mixed : ℝ)
  | ready (cache : EuclideanSpace ℝ ι)
      (baseline lookahead : Tests.ExactMomentRun (ι := ι) N) (mixed : ℝ)

namespace CoarsePrefixResult
variable {N : ℕ}
def startPassed : CoarsePrefixResult N ι → Bool
  | .startRejected .. => false
  | _ => true

def lookaheadPassed : CoarsePrefixResult N ι → Bool
  | .mixedRejected .. | .ready .. => true
  | _ => false

def isReady : CoarsePrefixResult N ι → Bool
  | .ready .. => true
  | _ => false

def queryCount (r : CoarsePrefixResult N ι) : ℕ :=
  if r.startPassed then 2 + 2 * N else 1 + N

end CoarsePrefixResult

/-- Both decisions below are pure, signed comparisons of stored statistics. -/
def finishCoarsePrefix (z cache : E) (v L ell : ℝ) {N : ℕ}
    (r0 r1 : Tests.ExactMomentRun (ι := ι) N) : CoarsePrefixResult N ι :=
  if r1.momentStatistic ≤ L then
    let mix := (Tests.runExactMixedTimeStored z v r0 r1).statistic
    if mix ≤ ell then .ready cache r0 r1 mix else .mixedRejected cache r0 r1 mix
  else .lookaheadRejected cache r0 r1

/-- No future score is consulted to select or account for a branch. -/
def afterBaselineProgram (s h : ℝ) (z cache : E) (δ L ell : ℝ) (N : ℕ)
    (g1 : Fin N → E) (r0 : Tests.ExactMomentRun (ι := ι) N) :
    ScoreProgram ι (CoarsePrefixResult N ι) :=
  if r0.momentStatistic ≤ L then
    (momentProgram (s + 3 * h) (Real.exp (3 * h))
      (Predictor.directEulerCurve s z cache (s + 3 * h)) cache δ N g1).map
      (finishCoarsePrefix z cache (Real.exp (3 * h)) L ell r0)
  else .done (.startRejected cache r0)

/-- One cache, baseline probes, then only the reached look-ahead probes. -/
def coarsePrefixProgram (s h : ℝ) (z : E) (δ L ell : ℝ) (N : ℕ)
    (g0 g1 : Fin N → E) : ScoreProgram ι (CoarsePrefixResult N ι) :=
  (normalizedAsk ⟨s, z⟩).bind fun cache =>
    (cachedMomentProgram s 1 z cache cache δ N g0).bind
      (afterBaselineProgram s h z cache δ L ell N g1)

theorem finishCoarsePrefix_startPassed (z cache : E) (v L ell : ℝ) {N : ℕ}
    (r0 r1 : Tests.ExactMomentRun (ι := ι) N) :
    (finishCoarsePrefix z cache v L ell r0 r1).startPassed = true := by
  by_cases h1 : r1.momentStatistic ≤ L
  · by_cases hm : (Tests.runExactMixedTimeStored z v r0 r1).statistic ≤ ell <;>
      simp [finishCoarsePrefix, h1, hm, CoarsePrefixResult.startPassed]
  · simp [finishCoarsePrefix, h1, CoarsePrefixResult.startPassed]

theorem afterBaselineProgram_atMost (s h : ℝ) (z cache : E) (δ L ell : ℝ)
    (N : ℕ) (g1 : Fin N → E) (r0 : Tests.ExactMomentRun (ι := ι) N) :
    CallsAtMost (N + 1) (afterBaselineProgram s h z cache δ L ell N g1 r0) := by
  unfold afterBaselineProgram
  split
  · exact ((momentProgram_exactCalls _ _ _ _ _ _ _).map _).atMost
  · exact .done _ _

theorem coarsePrefixProgram_atMost (s h : ℝ) (z : E) (δ L ell : ℝ)
    (N : ℕ) (g0 g1 : Fin N → E) :
    CallsAtMost (2 + 2 * N) (coarsePrefixProgram s h z δ L ell N g0 g1) := by
  have he := (normalizedAsk_exactCalls (⟨s, z⟩ : Oracle.ScoreEvaluation)).atMost.bind
    (fun cache => (cachedMomentProgram s 1 z cache cache δ N g0).bind
      (afterBaselineProgram s h z cache δ L ell N g1))
    (fun cache => (cachedMomentProgram_exactCalls s 1 z cache cache δ N g0).atMost.bind _
      (afterBaselineProgram_atMost s h z cache δ L ell N g1))
  convert he using 1 <;> first | omega | rfl

theorem mixedStored_no_calls (z : E) (v : ℝ) {N : ℕ}
    (r0 r1 : Tests.ExactMomentRun (ι := ι) N) :
    ExactCalls 0 (ScoreProgram.done (ι := ι) (Tests.runExactMixedTimeStored z v r0 r1)) :=
  .done _

end SqrtDiffusion.Algorithm.Execution
