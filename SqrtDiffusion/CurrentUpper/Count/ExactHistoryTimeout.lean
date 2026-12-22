import SqrtDiffusion.CurrentUpper.Count.RecordedTimeout

/-! Transport the same literal timeout to the original exact recorded comparison-history law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def comparisonExactLaw (pad : P.ComparisonPad) (n : ℕ) :=
  exactLaw
    (seededReadout (GaussianSelector.probeLaw (ι:=Fin d) (P.parameters.selectorCount d))
      (P.config.nativeSelector (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d) P.score)
      (P.config.nativeSelector_measurable P.comparisonTime P.gridSetup.count P.score P.score_measurable))
    (seededReadout (sourceGridNoiseLaw d (P.parameters.scaleCount d) (P.config.Jp*P.config.m))
      (sourceGridRecorder (N:=P.parameters.gridCount d) P.config P.score)
      (measurable_sourceGridRecorder P.config P.score P.score_measurable)) pad
    (pairRows (analyticPanelGridKernel prior (a:=P.config.a) (b:=P.config.b) P.hDprior P.moment
      P.heta.le (P.parameters.gridCount d)))
    (initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le
      (P.parameters.gridCount d))) n

theorem comparison_exactLaw_realization (pad : P.ComparisonPad) (n : ℕ) :
    MeasurePreserving (fun w : P.PhysicalSpace =>
      siteIndexedRecorded P.comparisonDraw pad (P.comparisonSample w) n)
      P.physicalLaw (P.comparisonExactLaw pad n) :=
  sourceGrid_site_physical_law P.config P.comparisonTime P.gridSetup.count prior P.hDprior P.moment
    P.heta.le P.score P.score_measurable pad n

theorem comparison_exactLaw_timeout_rate (pad : P.ComparisonPad) :
    let cap:=P.config.cap (P.parameters.gridCount d) (P.parameters.scaleCount d)
    (P.comparisonExactLaw pad cap).real {h | (stateAt cap h).1≠terminal (P.parameters.gridCount d)}≤
      (sourceGridCoefficient S+sourceCountFailureCoefficient S.source)*(P.parameters.ell d)^3*P.config.D*
        Real.exp (-(P.parameters.ell d)/1024)+
      sourceGridCoefficient S*(P.parameters.ell d)^6*P.esc^2/P.eta+P.epsilon^4/16 := by
  intro cap
  let E : Set (History (P.parameters.gridCount d) (P.parameters.scaleCount d)
      (EuclideanSpace ℝ (Fin d)) P.ComparisonData cap):={h | (stateAt cap h).1≠terminal (P.parameters.gridCount d)}
  have mE : MeasurableSet E :=
    ((measurableSet_singleton (terminal (P.parameters.gridCount d))).preimage
      (measurable_fst.comp (measurable_stateAt cap))).compl
  have hh:=P.comparison_exactLaw_realization pad cap
  have hMass:=congrArg (fun μ => μ.real E) hh.map_eq
  rw [map_measureReal_apply hh.measurable mE] at hMass
  change (P.comparisonExactLaw pad cap).real E≤_
  rw [←hMass]
  exact P.comparison_recorded_timeout_rate pad

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
