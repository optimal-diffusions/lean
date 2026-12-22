import SqrtDiffusion.CurrentUpper.Count.SitePrefixes
import SqrtDiffusion.CurrentUpper.Count.FullHistoryReadout
import SqrtDiffusion.CurrentUpper.SourcePhysicalHistoryLaw
import SqrtDiffusion.CurrentUpper.Count.ComparisonTimeout
import SqrtDiffusion.CurrentUpper.SourceSiteOutput
import SqrtDiffusion.Algorithm.NovemberGridCappedPhysicalTarget

/-! The common full-grid readout uses the original physical path, with terminal success at an exact cap tie. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem physicalRawHistory_incoming {k n : ℕ} (hk : k≤n) (w : P.PhysicalSpace) :
    retainedIncoming (P.physicalRawHistory n w) k=
      siteIndexedCurrent P.comparisonDraw 0 (P.comparisonSample w) k := by
  unfold physicalRawHistory
  rw [Count.retainedIncoming_siteIndexedRecorded _ _ _ _ hk]
  apply congrArg (readState (P.comparisonSample w).1)
  exact Count.siteIndexedRun_level_congr
    (sourceRawDraw (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d)
      (q:=P.parameters.selectorCount d) (NP:=P.config.Jp*P.config.m) P.config P.score)
    P.comparisonDraw 0 0 rfl (fun _ => rfl) (P.comparisonSample w) k

theorem physical_fullReadout (cap : ℕ) (w : P.PhysicalSpace) :
    Count.fullHistoryReadout P.config cap (P.physicalRawHistory (P.parameters.gridCount d) w)=
      P.config.nativeReadout (siteIndexedCurrent P.comparisonDraw 0 (P.comparisonSample w)
        (min cap (P.parameters.gridCount d))) := by
  unfold Count.fullHistoryReadout
  rw [P.physicalRawHistory_incoming (min_le_right _ _) w]

theorem physical_fullReadout_agree (cap : ℕ) (w : P.PhysicalSpace)
    (hw : P.comparisonCount 0 w≤cap) :
    Count.fullHistoryReadout P.config cap (P.physicalRawHistory (P.parameters.gridCount d) w)=
      Count.fullHistoryReadout P.config (P.parameters.gridCount d)
        (P.physicalRawHistory (P.parameters.gridCount d) w) := by
  rw [P.physical_fullReadout,P.physical_fullReadout,min_self]
  have hk : P.comparisonCount 0 w≤min cap (P.parameters.gridCount d):=
    le_min hw (P.comparisonCount_le_grid 0 w)
  have ht:= (Count.siteVisitCount_le_iff_terminal P.comparisonDraw 0 (P.comparisonSample w) _).1 hk
  have hN:=siteIndexed_terminal P.comparisonDraw 0 (P.comparisonSample w) (i:=P.parameters.gridCount d) le_rfl
  simp only [siteIndexedCurrent,ht,hN]

theorem physical_fullReadout_target :
    P.physicalLaw.map (fun w => Count.fullHistoryReadout P.config (P.parameters.gridCount d)
      (P.physicalRawHistory (P.parameters.gridCount d) w))=gaussianVarianceTarget prior P.delta := by
  have htarget:=sourceSite_terminal_output (q:=P.parameters.selectorCount d) (n:=P.parameters.gridCount d) P.config P.comparisonTime
    P.gridSetup.count le_rfl prior P.hDprior P.moment P.heta.le P.hdelta rfl
    P.score P.score_measurable (0 : P.ComparisonPad)
  change P.physicalLaw.map (fun w => Real.sqrt P.delta •
    (stateAt (P.parameters.gridCount d) (siteIndexedRecorded P.comparisonDraw 0
      (P.comparisonSample w) (P.parameters.gridCount d))).2)=_ at htarget
  have hscale : Real.exp (-P.config.b)=Real.sqrt P.delta:=exp_neg_terminalTime P.hdelta
  have heq : (fun w => Count.fullHistoryReadout P.config (P.parameters.gridCount d)
      (P.physicalRawHistory (P.parameters.gridCount d) w))=
      (fun w => Real.sqrt P.delta • (stateAt (P.parameters.gridCount d)
        (siteIndexedRecorded P.comparisonDraw 0 (P.comparisonSample w) (P.parameters.gridCount d))).2) := by
    funext w
    rw [P.physical_fullReadout,min_self,siteIndexed_stateAt]
    have ht:=siteIndexed_terminal P.comparisonDraw 0 (P.comparisonSample w)
      (i:=P.parameters.gridCount d) le_rfl
    simp only [ProgramConfig.nativeReadout,siteIndexedCurrent,ht,readState,ite_eq_left,hscale]
  rw [heq]
  exact htarget

theorem physical_fullReadout_cap_tv (cap : ℕ) :
    totalVariationDistance
      (P.physicalLaw.map (fun w => Count.fullHistoryReadout P.config cap
        (P.physicalRawHistory (P.parameters.gridCount d) w)))
      (gaussianVarianceTarget prior P.delta)≤P.physicalLaw.real {w | cap<P.comparisonCount 0 w} := by
  have hh := tv_common_source_outside P.physicalLaw
    (fun w => Count.fullHistoryReadout P.config cap (P.physicalRawHistory (P.parameters.gridCount d) w))
    (fun w => Count.fullHistoryReadout P.config (P.parameters.gridCount d) (P.physicalRawHistory (P.parameters.gridCount d) w))
    ((Count.measurable_fullHistoryReadout _ _).comp (P.physicalRawHistory_measurable _))
    ((Count.measurable_fullHistoryReadout _ _).comp (P.physicalRawHistory_measurable _))
    {w | cap<P.comparisonCount 0 w}
    (fun w hw => P.physical_fullReadout_agree cap w (le_of_not_gt hw))
  simpa only [P.physical_fullReadout_target] using hh

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
