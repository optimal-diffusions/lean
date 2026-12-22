import SqrtDiffusion.CurrentUpper.SourceSiteProblem

/-! Keep the actual configuration endpoints explicit in dependent physical path types. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

theorem comparisonTime (P : SourceSiteProblem S d prior) : P.config.a<P.config.b := P.gridSetup.time

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
