import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgStep
import SqrtDiffusion.Tests.ApproxMoment.KLStatistic
import SqrtDiffusion.Tests.CovarianceAntithetic

/-! # `main_upper_v3` with the forward KL stage: the cached covariance run with antithetic seeds

The second moment tests of the manuscript draw `J_cov` independent standard Gaussian directions `G_i` and evaluate the antithetic
pairs `G_i^± = ±G_i`; the paired difference is `D̂m_i = (m̂_i^{est,+} - m̂_i^{est,-})/(2√a)` (`appendix_algorithmic_details.tex`,
"Second moment test").  The v3 run `dirApproxV3CovProgram` (interpreted as `Tests.runCovarianceCached`) divides by `√(2a)`, the
normalization for two independent probes; at the pair `(G, -G)` its statistic is `√2` times the manuscript's.

`dirApproxV3KLCovProgram` makes the same `2 J_cov` evaluations at the pairs `(G_i, -G_i)` and rescales the stored probes and the
statistic by `(√2)⁻¹` (`Tests.covarianceRunAntithetic`).  The stored query points and returned estimates are unchanged, so the
arrays of the forward KL statistic are the same; only `probes` and `statistic` differ.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The antithetic pairs `(G_i, -G_i)`. -/
def dirApproxV3KLPairOf {J : ℕ} (G : Fin J → EuclideanSpace ℝ ι) : Fin J → E × E :=
  fun i => (G i, -G i)

/-- The antithetic record at `(u, x)` centred at `c`: the stored run is `Tests.runCovarianceAntithetic`. -/
def dirApproxV3KLCovRecordOf (score : ℝ → E → E) (u a : ℝ) (x c : E) (J : ℕ) (G : Fin J → E) :
    DirApproxV3CovRecord J ι :=
  ⟨u, x, c, dirApproxV3KLPairOf G, Tests.runCovarianceAntithetic (Oracle.normalizedField score) u a x c J G⟩

/-- The raw events of the antithetic run: the probes `G_i` and `-G_i` in `Fin` order, positive then negative. -/
def dirApproxV3KLCovEvents (score : ℝ → E → E) (u a : ℝ) (x c : E) (J : ℕ) (G : Fin J → E) :
    List (ScoreEvent ι) :=
  dirApproxV3CovEvents score u a x c J (dirApproxV3KLPairOf G)

/-- The cached covariance run with antithetic seeds: `2 J` evaluations, probes `(m̂⁺ - m̂⁻)/(2√a)`. -/
def dirApproxV3KLCovProgram (u a : ℝ) (x c : E) (J : ℕ) (G : Fin J → E) :
    ScoreProgram ι (DirApproxV3CovRecord J ι) :=
  (dirApproxV3CovProgram u a x c J (dirApproxV3KLPairOf G)).map fun r =>
    { r with run := Tests.covarianceRunAntithetic r.run }

theorem dirApproxV3KLCovProgram_exactCalls (u a : ℝ) (x c : E) (J : ℕ) (G : Fin J → E) :
    ExactCalls (2 * J) (dirApproxV3KLCovProgram u a x c J G) :=
  (dirApproxV3CovProgram_exactCalls u a x c J (dirApproxV3KLPairOf G)).map _

theorem run_dirApproxV3KLCovProgram (score : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x c : E) (J : ℕ)
    (G : Fin J → E) :
    run score (dirApproxV3KLCovProgram u a x c J G) =
      (dirApproxV3KLCovRecordOf score u a x c J G, dirApproxV3KLCovEvents score u a x c J G) := by
  simp only [dirApproxV3KLCovProgram, run_map, run_dirApproxV3CovProgram score u a ha]
  rfl

theorem dirApproxV3KLCovEvents_length (score : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x c : E) (J : ℕ)
    (G : Fin J → E) : (dirApproxV3KLCovEvents score u a x c J G).length = 2 * J :=
  dirApproxV3CovEvents_length score u a ha x c J (dirApproxV3KLPairOf G)

/-- The statistic of the antithetic record is `Ŝ_cov = RMS((m̂⁺ - m̂⁻)/(2√a))`. -/
theorem dirApproxV3KLCovRecordOf_statistic (score : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x c : E) (J : ℕ)
    (G : Fin J → E) :
    (dirApproxV3KLCovRecordOf score u a x c J G).run.statistic =
      Tests.covarianceEstimateStatisticA (Oracle.normalizedField score) u a x c J G :=
  Tests.runCovarianceAntithetic_statistic _ u a ha x c J G

/-- The stored plus and minus estimates are those of the pair run at `(G_i, -G_i)`. -/
theorem dirApproxV3KLCovRecordOf_plus (score : ℝ → E → E) (u a : ℝ) (x c : E) (J : ℕ) (G : Fin J → E)
    (i : Fin J) :
    (dirApproxV3KLCovRecordOf score u a x c J G).run.plusEstimates i =
      Tests.covarianceProbeEstimate (Oracle.normalizedField score) u a x c (G i) := rfl

theorem dirApproxV3KLCovRecordOf_minus (score : ℝ → E → E) (u a : ℝ) (x c : E) (J : ℕ) (G : Fin J → E)
    (i : Fin J) :
    (dirApproxV3KLCovRecordOf score u a x c J G).run.minusEstimates i =
      Tests.covarianceProbeEstimate (Oracle.normalizedField score) u a x c (-G i) := rfl

end SqrtDiffusion.Algorithm.Execution
