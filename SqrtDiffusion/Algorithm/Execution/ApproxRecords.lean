import SqrtDiffusion.Algorithm.Execution.ApproxEstimateProgram

/-! # Records of the approximate-score local step

Each posterior mean estimate and each covariance test is stored together with its nominal point and
the Gaussian draws actually used, so that the later propagation induction can read the nominal
points, the returned estimates and the test statistics from the record.  The values are those of
the existing `Oracle.EstimateRun` and `Tests.CovarianceRun`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A posterior mean estimate at the nominal point `(time, point)` with the draws `seeds = (G₀, G₁)`
(on a fine interval `G₁` is not read). -/
structure ApproxEstimateRecord (ι : Type u) where
  time : ℝ
  point : EuclideanSpace ℝ ι
  seeds : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  run : Oracle.EstimateRun (ι := ι)

/-- A covariance test at the nominal point `(time, point)` with the anchor draw and the `J` probe
pairs actually used. -/
structure ApproxCovarianceRecord (J : ℕ) (ι : Type u) [Fintype ι] where
  time : ℝ
  point : EuclideanSpace ℝ ι
  seeds : EuclideanSpace ℝ ι × (Fin J → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  run : Tests.CovarianceRun (ι := ι) J

/-- The estimate program, wrapped with its nominal point and draws. -/
def approxEstimateRecordProgram (branch : Oracle.EstimateBranch) (u a : ℝ) (x : E)
    (g : E × E) : ScoreProgram ι (ApproxEstimateRecord ι) :=
  (approxEstimateProgram branch u a x g.1 g.2).map fun r => ⟨u, x, g, r⟩

/-- The covariance program, wrapped with its nominal point and draws. -/
def approxCovarianceRecordProgram (u a : ℝ) (x : E) (J : ℕ)
    (g : E × (Fin J → E × E)) : ScoreProgram ι (ApproxCovarianceRecord J ι) :=
  (approxCovarianceProgram u a x g.1 J g.2).map fun r => ⟨u, x, g, r⟩

theorem approxEstimateRecordProgram_exactCalls (branch : Oracle.EstimateBranch) (u a : ℝ)
    (x : E) (g : E × E) :
    ExactCalls (approxBranchCount branch) (approxEstimateRecordProgram branch u a x g) :=
  (approxEstimateProgram_exactCalls branch u a x g.1 g.2).map _

theorem approxCovarianceRecordProgram_exactCalls (u a : ℝ) (x : E) (J : ℕ)
    (g : E × (Fin J → E × E)) :
    ExactCalls (1 + 2 * J) (approxCovarianceRecordProgram u a x J g) :=
  (approxCovarianceProgram_exactCalls u a x g.1 J g.2).map _

theorem run_approxEstimateRecordProgram (score : ℝ → E → E) (branch : Oracle.EstimateBranch)
    (u a : ℝ) (x : E) (g : E × E) :
    run score (approxEstimateRecordProgram branch u a x g) =
      (⟨u, x, g, Oracle.runEstimate branch (Oracle.normalizedField score) u a x g.1 g.2⟩,
        (Oracle.runEstimate branch (Oracle.normalizedField score) u a x g.1 g.2).evaluations.map
          (scoreEvent score)) := by
  simp only [approxEstimateRecordProgram, run_map, run_approxEstimateProgram]

theorem run_approxCovarianceRecordProgram (score : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x : E)
    (J : ℕ) (g : E × (Fin J → E × E)) :
    run score (approxCovarianceRecordProgram u a x J g) =
      (⟨u, x, g, Tests.runCovariance (Oracle.normalizedField score) u a x g.1 J g.2⟩,
        scoreEvent score (approxAnchorEvaluation u a x g.1) ::
          approxProbeEvents u a x score (Oracle.queryScale a •
            (approxAnchorEvaluation u a x g.1).evaluate score) J g.2) := by
  simp only [approxCovarianceRecordProgram, run_map, run_approxCovarianceProgram u a x score ha]

/-- The acceptance rule `S ≤ κ ℓ` (`eq:acceptance-rule`): accept iff the statistic does not exceed
the critical value `κ ℓ`. -/
def approxAccepts (S κ ℓ : ℝ) : Bool := decide (S ≤ κ * ℓ)

theorem approxAccepts_iff (S κ ℓ : ℝ) : approxAccepts S κ ℓ = true ↔ S ≤ κ * ℓ := by
  simp [approxAccepts]

end SqrtDiffusion.Algorithm.Execution
