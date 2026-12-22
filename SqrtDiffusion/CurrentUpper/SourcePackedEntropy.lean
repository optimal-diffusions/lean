import SqrtDiffusion.CurrentUpper.SourceRecoveryLaw
import SqrtDiffusion.CurrentUpper.SourceHistoryKL

/-! Exact equality of raw and augmented history KL on the two actual
source laws. The omitted selector metadata are recovered on both laws. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

def exactHistoryAtDepth (n : ℕ):=
  sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
    P.score P.score_measurable P.exactEndpointFamily
    ((Channel.outputLaw prior P.config.a).map (startTag (N:=P.parameters.gridCount d))) n

def auxiliaryHistoryAtDepth (F : SourceKernelFamily P) (n : ℕ):=
  sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
    P.score P.score_measurable F.auxiliary
    ((Channel.outputLaw prior P.config.a).map (startTag (N:=P.parameters.gridCount d))) n

instance (n : ℕ) : IsProbabilityMeasure (P.exactHistoryAtDepth n):=by unfold exactHistoryAtDepth; infer_instance
instance (F : SourceKernelFamily P) (n : ℕ) : IsProbabilityMeasure (P.auxiliaryHistoryAtDepth F n):=by
  unfold auxiliaryHistoryAtDepth
  infer_instance

theorem rawExactLaw_packed (n : ℕ) :
    (P.scoreRawExactLaw n).map (sourceRetainRecorded 0 n)=P.exactHistoryAtDepth n:=by
  have H:=sourceRaw_exactLaw_packed (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
    P.score P.score_measurable P.nativeExactRows
    (initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le (P.parameters.gridCount d))) n
  change (P.scoreRawExactLaw n).map (sourceRetainRecorded 0 n)=_ at H
  rw [analyticPanelGrid_initialMarginal prior P.hDprior P.moment P.heta.le P.comparisonTime.le P.gridSetup.count] at H
  exact H

theorem rawAuxiliaryLaw_packed (F : SourceKernelFamily P) (n : ℕ) :
    (P.rawAuxiliaryLaw F n).map (sourceRetainRecorded 0 n)=P.auxiliaryHistoryAtDepth F n:=by
  have H:=sourceRaw_implLaw_packed (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
    P.score P.score_measurable F.auxiliary
    (initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le (P.parameters.gridCount d))) n
  change (P.rawAuxiliaryLaw F n).map (sourceRetainRecorded 0 n)=_ at H
  rw [analyticPanelGrid_initialMarginal prior P.hDprior P.moment P.heta.le P.comparisonTime.le P.gridSetup.count] at H
  exact H

set_option maxHeartbeats 800000 in
theorem augmented_history_KL_eq_raw (F : SourceKernelFamily P) (n : ℕ) :
    klDiv (P.exactHistoryAtDepth n) (P.auxiliaryHistoryAtDepth F n)=
      klDiv (P.scoreRawExactLaw n) (P.rawAuxiliaryLaw F n):=by
  let mu:=(initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le
    (P.parameters.gridCount d))).map (startTag (N:=P.parameters.gridCount d))
  let C:=exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows
  let D:=implComplete (sourceRawAuxiliaryFamily (q:=P.parameters.selectorCount d) P.config P.score P.score_measurable F.auxiliary)
  have H:=sourceRecording_packed_KL_eq P.config P.comparisonTime P.gridSetup.count P.score P.score_measurable mu C D n
  change klDiv ((P.scoreRawExactLaw n).map (sourceRetainRecorded 0 n))
    ((P.rawAuxiliaryLaw F n).map (sourceRetainRecorded 0 n))=klDiv (P.scoreRawExactLaw n) (P.rawAuxiliaryLaw F n) at H
  rw [P.rawExactLaw_packed n,P.rawAuxiliaryLaw_packed F n] at H
  exact H

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
