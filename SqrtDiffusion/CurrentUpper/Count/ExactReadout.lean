import SqrtDiffusion.CurrentUpper.Count.PhysicalReadout

/-! Exact full histories pay only the physical timeout under the common native capped readout. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def exactFullHistoryLaw := sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d)
  P.config P.comparisonTime P.gridSetup.count P.score P.score_measurable P.exactEndpointFamily
  ((Channel.outputLaw prior P.config.a).map (startTag (N:=P.parameters.gridCount d))) (P.parameters.gridCount d)

instance exactFullHistoryLaw_probability : IsProbabilityMeasure P.exactFullHistoryLaw:=by
  unfold exactFullHistoryLaw
  infer_instance

theorem exact_fullReadout_physical (cap : ℕ) :
    P.exactFullHistoryLaw.map (Count.fullHistoryReadout P.config cap)=
      P.physicalLaw.map (fun w => Count.fullHistoryReadout P.config cap
        (P.physicalRawHistory (P.parameters.gridCount d) w)) := by
  have h:=P.physicalRawHistory_law (P.parameters.gridCount d)
  change P.physicalLaw.map (P.physicalRawHistory (P.parameters.gridCount d))=P.exactFullHistoryLaw at h
  rw [←h]
  exact Measure.map_map (Count.measurable_fullHistoryReadout _ _) (P.physicalRawHistory_measurable _)

theorem exact_fullReadout_target_tv (cap : ℕ) :
    totalVariationDistance (gaussianVarianceTarget prior P.delta)
      (P.exactFullHistoryLaw.map (Count.fullHistoryReadout P.config cap))≤
        P.physicalLaw.real {w | cap<P.comparisonCount 0 w} := by
  have h:=P.physical_fullReadout_cap_tv cap
  simpa only [←P.exact_fullReadout_physical cap,totalVariationDistance_comm] using h

theorem exact_fullReadout_timeout_sharp :
    totalVariationDistance (gaussianVarianceTarget prior P.delta)
      (P.exactFullHistoryLaw.map (Count.fullHistoryReadout P.config
        (P.config.cap (P.parameters.gridCount d) (P.parameters.scaleCount d))))≤
      P.comparisonGridNumeric+P.comparisonGridScore+P.comparisonCountNumeric+
        Real.exp (-4*(P.config.b-P.config.a)) :=
  (P.exact_fullReadout_target_tv _).trans (P.comparison_timeout_sharp 0)

/-- Boundary regression: a cap equal to the first terminal visit is success. -/
theorem physical_fullReadout_cap_tie (w : P.PhysicalSpace) :
    Count.fullHistoryReadout P.config (P.comparisonCount 0 w)
      (P.physicalRawHistory (P.parameters.gridCount d) w)=
    Count.fullHistoryReadout P.config (P.parameters.gridCount d)
      (P.physicalRawHistory (P.parameters.gridCount d) w):=
  P.physical_fullReadout_agree _ w le_rfl

/-- Boundary regression: above the fine-grid depth there is no cap damage. -/
theorem exact_fullReadout_above_grid {cap : ℕ} (hc : P.parameters.gridCount d≤cap) :
    P.exactFullHistoryLaw.map (Count.fullHistoryReadout P.config cap)=
      gaussianVarianceTarget prior P.delta := by
  rw [Count.fullHistoryReadout_above_grid _ hc,P.exact_fullReadout_physical]
  exact P.physical_fullReadout_target

/-- Boundary regression: equality with the fine-grid depth is also exact. -/
theorem exact_fullReadout_at_grid :
    P.exactFullHistoryLaw.map (Count.fullHistoryReadout P.config (P.parameters.gridCount d))=
      gaussianVarianceTarget prior P.delta := P.exact_fullReadout_above_grid le_rfl

/-- No off-by-one failure event remains at or above the fine-grid depth. -/
theorem physical_timeout_above_grid {cap : ℕ} (hc : P.parameters.gridCount d≤cap) :
    {w : P.PhysicalSpace | cap<P.comparisonCount 0 w}=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact not_lt_of_ge ((P.comparisonCount_le_grid 0 w).trans hc) hw

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
