import SqrtDiffusion.Algorithm.Execution.ScoreProgramRawFailure
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgStep

/-! # Reached coarse predictor stages and literal raw-score failures

The cache is included before any rejection. Euler calls, Picard rounds and
validation calls appear only when the actual preceding program reaches them.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem rawScoreTraceFailure_prefix_run_iff
    (prior : Measure E) [IsProbabilityMeasure prior]
    (threshold : Oracle.ScoreEvaluation (ι := ι)→ℝ)
    (P : DirApproxParams) (s h : ℝ) (z : E) (sd : DirApproxV3KLSeeds P ι)
    (score : ℝ→E→E) (ha : 0<P.a) :
    let cache := Oracle.normalizedField score s z
    let c0 := dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)
    rawScoreTraceFailure prior threshold (run score (dirApproxV3KLPrefixProgram P s h z sd)).2↔
      threshold (dirApproxV3CacheEvaluation s z)<
        ‖Oracle.normalizedField score s z-Channel.posteriorMean prior s z‖ ∨
      rawScoreTraceFailure prior threshold
        (dirApproxV3KLCovEvents score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)) ∨
      (approxAccepts c0.run.statistic P.κmom P.L=true ∧
        rawScoreTraceFailure prior threshold (dirApproxV3KLEulerBlockEvents P s h z cache sd score)) := by
  dsimp only
  rw [run_dirApproxV3KLPrefixProgram P s h z sd score ha]
  dsimp only [dirApproxV3KLPrefixEvents]
  have hcons (tr : List (ScoreEvent ι)) :
      rawScoreTraceFailure prior threshold (scoreEvent score (dirApproxV3CacheEvaluation s z)::tr)↔
        threshold (dirApproxV3CacheEvaluation s z)<‖Oracle.normalizedField score s z-Channel.posteriorMean prior s z‖ ∨
        rawScoreTraceFailure prior threshold tr := by
    simp [rawScoreTraceFailure,scoreEventNormalizedError,scoreEvent,dirApproxV3CacheEvaluation,
      Oracle.normalizedField,Oracle.ScoreEvaluation.variance,Oracle.ScoreEvaluation.physicalPoint]
  rw [hcons,rawScoreTraceFailure_append_iff]
  by_cases hs : approxAccepts
      (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z) P.Jcov
        (dirApproxV3KLDirs sd 0)).run.statistic P.κmom P.L=true
  · simp only [hs,ite_true,true_and]
  · simp [hs,rawScoreTraceFailure_nil]

theorem rawScoreTraceFailure_coarse_run_iff
    (prior : Measure E) [IsProbabilityMeasure prior]
    (threshold : Oracle.ScoreEvaluation (ι := ι)→ℝ)
    (P : DirApproxParams) (hJ : 2≤P.J) (hNv : 0<P.Nval)
    (s h : ℝ) (z : E) (sd : DirApproxV3KLSeeds P ι) (score : ℝ→E→E) :
    rawScoreTraceFailure prior threshold (run score (dirApproxV3KLCoarseProgram P hJ hNv s h z sd)).2↔
      rawScoreTraceFailure prior threshold (run score (dirApproxV3KLPrefixProgram P s h z sd)).2 ∨
      (match (run score (dirApproxV3KLPrefixProgram P s h z sd)).1 with
      | .ready cache _ _ =>
        let loop := run score (dirApproxV3KLLoopProgram P hJ s h z cache sd P.K 0 none)
        rawScoreTraceFailure prior threshold loop.2 ∨
          (loop.1.1=true ∧ rawScoreTraceFailure prior threshold
            (run score (dirApproxV3ResidualProgram hJ hNv s h z cache loop.1.2.1 P.a sd.residual)).2)
      | _ => False) := by
  unfold dirApproxV3KLCoarseProgram
  rw [rawScoreTraceFailure_run_bind_iff]
  apply or_congr Iff.rfl
  generalize (run score (dirApproxV3KLPrefixProgram P s h z sd)).1=pr
  cases pr with
  | startRejected cache c0 => simp [ScoreProgram.run,rawScoreTraceFailure]
  | eulerRejected cache c0 cs => simp [ScoreProgram.run,rawScoreTraceFailure]
  | klRejected cache c0 cs => simp [ScoreProgram.run,rawScoreTraceFailure]
  | ready cache c0 cs =>
    rw [rawScoreTraceFailure_run_bind_iff]
    apply or_congr Iff.rfl
    by_cases hl : (run score (dirApproxV3KLLoopProgram P hJ s h z cache sd P.K 0 none)).1.1=true
    · simp [hl,run_map]
    · simp [hl,ScoreProgram.run,rawScoreTraceFailure]

end SqrtDiffusion.Algorithm.Execution
