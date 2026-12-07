import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgActual
import SqrtDiffusion.Tests.ApproxMoment.V3AntitheticStart

/-! # `main_upper_v3` with the forward KL stage: the program's tests are the statements of `Tests/`

The decisions of the coarse step with the forward KL stage are the acceptance of the antithetic statistics whose Gaussian
guarantees are `Tests.covarianceTestA_gaussian_guarantee` and `Tests.approxMomA_gaussian_guarantee`
(`Tests/CovarianceAntithetic.lean`, `Tests/ApproxMoment/V3AntitheticStart.lean`), on the direction-array law
`Measure.pi (stdGaussian E)`:

* the starting test is `Ŝ_cov = covarianceEstimateStatisticA` at `(s, z)` with the cache as anchor;
* the second moment test at the Euler point `j` and at an auxiliary point is `approxMomStatisticA` with `i₀ = 0`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- **The moment statistic of an antithetic run is `Tests.approxMomStatisticA`** (retained probe: the first positive probe). -/
theorem dirApproxMomentStatistic_antithetic (field : ℝ → E → E) (s v a : ℝ) (ha : 0 < a) (x anchor cache : E)
    (J : ℕ) (hJ : 0 < J) (G : Fin J → E) :
    dirApproxMomentStatistic v cache
        (Tests.runCovarianceAntithetic field (s + Real.log v) a x anchor J G) =
      Tests.approxMomStatisticA field s v a x anchor cache J ⟨0, hJ⟩ G := by
  unfold dirApproxMomentStatistic Tests.approxMomStatisticA Tests.approxMomRetainedProbeA dirApproxFirstProbe
  rw [Tests.runCovarianceAntithetic_statistic field _ a ha x anchor J G]
  simp only [hJ, dite_true]
  rfl

/-- **The second moment test at the Euler point `j` is `Ŝ_mom` of `Tests.approxMomStatisticA`** at the scale `v_j`. -/
theorem dirApproxV3KLEulerAccept_eq (P : DirApproxParams) (ha : 0 < P.a) (hJ : 0 < P.Jcov) (score : ℝ → E → E)
    (s h : ℝ) (z cache : E) (sd : DirApproxV3KLSeeds P ι) (j : Fin (P.J + 2)) :
    dirApproxV3KLEulerAccept P h cache (j, dirApproxV3KLEulerRecordOf P s h z cache sd score j) =
      approxAccepts (Tests.approxMomStatisticA (Oracle.normalizedField score) s (dirApproxV3KLScale P h j) P.a
        (dirApproxV3KLPoint P h z cache j) (dirApproxV3KLCenter P h cache j) cache P.Jcov ⟨0, hJ⟩
        (dirApproxV3KLDirs sd j)) P.κmom P.L := by
  unfold dirApproxV3KLEulerAccept dirApproxV3KLEulerRecordOf
  have := dirApproxMomentStatistic_antithetic (Oracle.normalizedField score) s (dirApproxV3KLScale P h j) P.a ha
    (dirApproxV3KLPoint P h z cache j) (dirApproxV3KLCenter P h cache j) cache P.Jcov hJ (dirApproxV3KLDirs sd j)
  exact congrArg (fun S => approxAccepts S P.κmom P.L) this

/-- The starting test is `Ŝ_cov = covarianceEstimateStatisticA` at `(s, z)` with the cache as anchor. -/
theorem dirApproxV3KL_startStatistic_eq (P : DirApproxParams) (ha : 0 < P.a) (score : ℝ → E → E) (s : ℝ)
    (z cache : E) (sd : DirApproxV3KLSeeds P ι) :
    (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)).run.statistic =
      Tests.covarianceEstimateStatisticA (Oracle.normalizedField score) s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0) :=
  dirApproxV3KLCovRecordOf_statistic score s P.a ha z cache P.Jcov _

end SqrtDiffusion.Algorithm.Execution
