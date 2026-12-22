import SqrtDiffusion.CurrentUpper.Count.ComparisonTimeout

/-! The same comparison timeout on the exact recorded-history state, with terminal ties retained. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

theorem comparison_recorded_timeout (pad : P.ComparisonPad) (w : P.PhysicalSpace) (cap : ℕ) :
    (stateAt cap (siteIndexedRecorded P.comparisonDraw pad (P.comparisonSample w) cap)).1≠
      terminal (P.parameters.gridCount d) ↔ cap<P.comparisonCount pad w := by
  rw [siteIndexed_stateAt]
  exact P.comparisonCount_timeout pad w cap

theorem comparison_recorded_terminal_grid (pad : P.ComparisonPad) (w : P.PhysicalSpace)
    {cap : ℕ} (hc : P.parameters.gridCount d≤cap) :
    (stateAt cap (siteIndexedRecorded P.comparisonDraw pad (P.comparisonSample w) cap)).1=
      terminal (P.parameters.gridCount d) := by
  rw [siteIndexed_stateAt]
  exact Count.siteVisitCount_full_grid _ _ _ cap hc

theorem comparison_recorded_timeout_rate (pad : P.ComparisonPad) :
    let cap:=P.config.cap (P.parameters.gridCount d) (P.parameters.scaleCount d)
    P.physicalLaw.real {w | (stateAt cap (siteIndexedRecorded P.comparisonDraw pad (P.comparisonSample w) cap)).1≠
      terminal (P.parameters.gridCount d)}≤
      (sourceGridCoefficient S+sourceCountFailureCoefficient S.source)*(P.parameters.ell d)^3*P.config.D*
        Real.exp (-(P.parameters.ell d)/1024)+
      sourceGridCoefficient S*(P.parameters.ell d)^6*P.esc^2/P.eta+P.epsilon^4/16 := by
  intro cap
  have he : {w | (stateAt cap (siteIndexedRecorded P.comparisonDraw pad (P.comparisonSample w) cap)).1≠
      terminal (P.parameters.gridCount d)}=P.comparisonTimeout pad := by
    ext w
    exact P.comparison_recorded_timeout pad w cap
  rw [he]
  exact P.comparison_timeout_rate pad

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
