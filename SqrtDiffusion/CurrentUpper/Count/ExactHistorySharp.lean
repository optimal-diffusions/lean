import SqrtDiffusion.CurrentUpper.Count.ExactHistoryTimeout

/-! Preserve the separate sharp terms on the actual exact history law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

theorem comparison_exactLaw_timeout_mass (pad : P.ComparisonPad) (cap : ℕ) :
    (P.comparisonExactLaw pad cap).real {h | (stateAt cap h).1≠terminal (P.parameters.gridCount d)}=
      P.physicalLaw.real {w | cap<P.comparisonCount pad w} := by
  let E : Set (History (P.parameters.gridCount d) (P.parameters.scaleCount d)
      (EuclideanSpace ℝ (Fin d)) P.ComparisonData cap):={h | (stateAt cap h).1≠terminal (P.parameters.gridCount d)}
  have mE : MeasurableSet E:=
    ((measurableSet_singleton (terminal (P.parameters.gridCount d))).preimage
      (measurable_fst.comp (measurable_stateAt cap))).compl
  have hh:=P.comparison_exactLaw_realization pad cap
  have hMass:=congrArg (fun μ => μ.real E) hh.map_eq
  rw [map_measureReal_apply hh.measurable mE] at hMass
  calc
    _=P.physicalLaw.real ((fun w => siteIndexedRecorded P.comparisonDraw pad (P.comparisonSample w) cap) ⁻¹' E):=hMass.symm
    _=_:=congrArg P.physicalLaw.real (Set.ext (fun w => P.comparison_recorded_timeout pad w cap))

theorem comparison_exactLaw_timeout_sharp (pad : P.ComparisonPad) :
    let cap:=P.config.cap (P.parameters.gridCount d) (P.parameters.scaleCount d)
    (P.comparisonExactLaw pad cap).real {h | (stateAt cap h).1≠terminal (P.parameters.gridCount d)}≤
      P.comparisonGridNumeric+P.comparisonGridScore+P.comparisonCountNumeric+
        Real.exp (-4*(P.config.b-P.config.a)) := by
  intro cap
  rw [P.comparison_exactLaw_timeout_mass]
  exact P.comparison_timeout_sharp pad

theorem comparison_exactLaw_terminal_after_grid (pad : P.ComparisonPad) {cap : ℕ}
    (hc : P.parameters.gridCount d≤cap) :
    (P.comparisonExactLaw pad cap) {h | (stateAt cap h).1≠terminal (P.parameters.gridCount d)}=0 := by
  let E : Set (History (P.parameters.gridCount d) (P.parameters.scaleCount d)
      (EuclideanSpace ℝ (Fin d)) P.ComparisonData cap):={h | (stateAt cap h).1≠terminal (P.parameters.gridCount d)}
  have mE : MeasurableSet E:=
    ((measurableSet_singleton (terminal (P.parameters.gridCount d))).preimage
      (measurable_fst.comp (measurable_stateAt cap))).compl
  have hh:=P.comparison_exactLaw_realization pad cap
  change (P.comparisonExactLaw pad cap) E=0
  rw [←hh.map_eq,Measure.map_apply hh.measurable mE]
  have hEmpty : (fun w => siteIndexedRecorded P.comparisonDraw pad (P.comparisonSample w) cap) ⁻¹' E=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hw (P.comparison_recorded_terminal_grid pad w hc)
  rw [hEmpty,measure_empty]

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
