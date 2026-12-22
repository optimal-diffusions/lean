import SqrtDiffusion.CurrentUpper.SourceRawPackedLaw
import SqrtDiffusion.CurrentUpper.SourcePhysicalRawHistory
import SqrtDiffusion.CurrentUpper.Count.RawScoreBudget
import SqrtDiffusion.Algorithm.NovemberGridGaussianInitialization

/-! The all-array augmented exact history is the original one physical
reverse path with deterministic-site independent arrays, at every horizon. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

def nativeExactRows : Addr (P.parameters.gridCount d) (P.parameters.scaleCount d) → Kernel X X:=
  pairRows (analyticPanelGridKernel prior (a:=P.config.a) (b:=P.config.b) P.hDprior P.moment P.heta.le
    (P.parameters.gridCount d))

instance nativeExactRows_markov : ∀ k,IsMarkovKernel (P.nativeExactRows k):=fun _ => by
  unfold nativeExactRows
  infer_instance

def exactEndpointFamily:=sourceExactFamily P.config P.nativeExactRows
instance exactEndpointFamily_markov : ∀ k,IsMarkovKernel (P.exactEndpointFamily k):=
  sourceExactFamily_markov P.config P.nativeExactRows

set_option maxHeartbeats 800000 in
theorem physicalRawHistory_law (n : ℕ) :
    P.physicalLaw.map (P.physicalRawHistory n)=
      sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
        P.score P.score_measurable P.exactEndpointFamily
        ((Channel.outputLaw prior P.config.a).map (startTag (N:=P.parameters.gridCount d))) n:=by
  have hreal:=P.scoreRawExactLaw_realization n
  have hm:=measurable_sourceRetainRecorded (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d) (Z:=X) (U:=P.ScoreRawData) 0 n
  have hpacked : P.physicalLaw.map (P.physicalRawHistory n)=
      (P.scoreRawExactLaw n).map (sourceRetainRecorded 0 n):=by
    rw [←hreal.map_eq]
    exact (Measure.map_map hm hreal.measurable).symm
  have H:=sourceRaw_exactLaw_packed (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
    P.score P.score_measurable P.nativeExactRows
    (initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le (P.parameters.gridCount d))) n
  change (P.scoreRawExactLaw n).map (sourceRetainRecorded 0 n)=_ at H
  rw [analyticPanelGrid_initialMarginal prior P.hDprior P.moment P.heta.le P.comparisonTime.le P.gridSetup.count] at H
  exact hpacked.trans H

theorem exactHistory_bad_union_bound (n : ℕ) :
    let ell:=P.parameters.ell d
    let J:=P.parameters.scaleCount d
    let N:=P.parameters.gridCount d
    let T:=P.config.b-P.config.a
    (sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
      P.score P.score_measurable P.exactEndpointFamily
      ((Channel.outputLaw prior P.config.a).map (startTag (N:=N))) n).real
      {h | ¬RetainedAllGood P.augmentedGood h}≤
      sourceSiteCoefficient S*(((N+1:ℕ):ℝ)*((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+
        ell^4*P.esc^2/P.eta*(((J+1:ℕ):ℝ)*T)):=by
  intro ell J N T
  rw [←P.physicalRawHistory_law n]
  exact P.physicalRawHistory_bad_union_bound n

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
