import SqrtDiffusion.CurrentUpper.SourcePackedEntropy
import SqrtDiffusion.CurrentUpper.SourceEndpointEntropy
import SqrtDiffusion.CurrentUpper.SharedKLEquality
import SqrtDiffusion.CurrentUpper.SourceRetainedInput

/-! Literal expected conditional-entropy chain for the actual endpoint laws
on the full retained source history. Initial laws are identical; all selected
banks and candidate arrays remain in the conditioning history. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory InformationTheory Set Finset Preorder
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal BigOperators
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 400000 in
theorem raw_completion_entropy_selected (F : SourceKernelFamily P) (i : ℕ)
    (p : P.ScoreRawHistory i×Draw (P.parameters.scaleCount d) P.ScoreRawData)
    (hsel : sourceSelectedAt P.config P.score i p) :
    klDiv (exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows i p)
      (implComplete (sourceRawAuxiliaryFamily P.config P.score P.score_measurable F.auxiliary) i p)=
      P.endpointEntropy F (stateAt i p.1,p.2.2):=by
  have ha : p.2=sourceRawDraw P.config P.score (stateAt i p.1,p.2.2):=Prod.ext hsel rfl
  unfold endpointEntropy exactEndpointFamily
  rw [sourceExact_augmentedCompletion,sourceAuxiliary_augmentedCompletion,←ha]
  rfl

def retainedEntropy (F : SourceKernelFamily P) (n : ℕ)
    (h : SourceFullHistory P.config d (P.parameters.gridCount d) (P.parameters.scaleCount d) (P.parameters.selectorCount d)) : ℝ≥0∞:=
  ∑i : Fin n,P.endpointEntropy F (retainedIncoming h i.val,(retainedRecords h i.val).1)

theorem retainedEntropy_measurable (F : SourceKernelFamily P) (n : ℕ) : Measurable (P.retainedEntropy F n):=by
  apply Finset.measurable_sum
  intro i _
  exact (P.endpointEntropy_measurable F).comp ((measurable_retainedIncoming i.val).prodMk
    (((measurable_pi_apply i.val).comp measurable_retainedRecords).fst))

set_option maxHeartbeats 800000 in
theorem raw_history_KL_eq_expected (F : SourceKernelFamily P) (n : ℕ) :
    klDiv (P.scoreRawExactLaw n) (P.rawAuxiliaryLaw F n)=
      ∫⁻h,∑i : Fin n,
        klDiv (exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows i.val (recordedAugmentation i.val n i.isLt h))
          (implComplete (sourceRawAuxiliaryFamily P.config P.score P.score_measurable F.auxiliary) i.val
            (recordedAugmentation i.val n i.isLt h)) ∂P.scoreRawExactLaw n:=by
  exact klDiv_sharedRecordingLaw_eq_expected
    ((initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le
      (P.parameters.gridCount d))).map (startTag (N:=P.parameters.gridCount d)))
    (liftedRecording P.scoreRawRow.fst P.scoreRawRow.condKernel 0)
    (exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows)
    (implComplete (sourceRawAuxiliaryFamily P.config P.score P.score_measurable F.auxiliary)) n

set_option maxHeartbeats 800000 in
theorem augmented_history_KL_eq_expected (F : SourceKernelFamily P) (n : ℕ) :
    klDiv (P.exactHistoryAtDepth n) (P.auxiliaryHistoryAtDepth F n)=
      ∫⁻h,P.retainedEntropy F n h ∂P.exactHistoryAtDepth n:=by
  let mu:=(initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le
    (P.parameters.gridCount d))).map (startTag (N:=P.parameters.gridCount d))
  let C:=exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows
  have hsel:=sourceRecording_selected_ae (d:=d) (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d) (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count P.score P.score_measurable mu C n
  have hLaw : sharedRecordingLaw mu (liftedRecording P.scoreRawRow.fst P.scoreRawRow.condKernel 0) C n=
      P.scoreRawExactLaw n:=rfl
  dsimp only at hsel
  dsimp only [scoreRawRow] at hLaw
  rw [hLaw] at hsel
  have he : (∫⁻h,∑i : Fin n,
      klDiv (exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows i.val (recordedAugmentation i.val n i.isLt h))
        (implComplete (sourceRawAuxiliaryFamily P.config P.score P.score_measurable F.auxiliary) i.val
          (recordedAugmentation i.val n i.isLt h)) ∂P.scoreRawExactLaw n)=
      ∫⁻h,P.retainedEntropy F n (sourceRetainRecorded 0 n h) ∂P.scoreRawExactLaw n:=by
    apply lintegral_congr_ae
    filter_upwards [hsel] with h hh
    apply Finset.sum_congr rfl
    intro i _
    have hp : sourceSelectedAt P.config P.score i.val (recordedAugmentation i.val n i.isLt h):=hh i
    have H:=P.raw_completion_entropy_selected F i.val (recordedAugmentation i.val n i.isLt h) hp
    have hi : (stateAt i.val (recordedAugmentation i.val n i.isLt h).1,
        (recordedAugmentation i.val n i.isLt h).2.2)=
        (retainedIncoming (sourceRetainRecorded 0 n h) i.val,(retainedRecords (sourceRetainRecorded 0 n h) i.val).1):=
      (sourceRetainRecorded_input 0 n h i).symm
    exact H.trans (congrArg (P.endpointEntropy F) hi)
  have hm:=lintegral_map (μ:=P.scoreRawExactLaw n) (P.retainedEntropy_measurable F n)
    (measurable_sourceRetainRecorded 0 n)
  rw [P.rawExactLaw_packed n] at hm
  exact (P.augmented_history_KL_eq_raw F n).trans ((P.raw_history_KL_eq_expected F n).trans (he.trans hm.symm))

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
