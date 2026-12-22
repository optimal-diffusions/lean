import SqrtDiffusion.CurrentUpper.SourceRawCompletionKL
import SqrtDiffusion.CurrentUpper.SharedRecordedKL

/-! The actual exact and auxiliary all-array histories obey the source KL
budget. The heat-score risk is used only through unconditional exact-law
row-score integration; predictor/test outcomes impose no extra premise. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal BigOperators
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

instance scoreRawExactLaw_probability (n : ℕ) : IsProbabilityMeasure (P.scoreRawExactLaw n):=by
  unfold scoreRawExactLaw
  infer_instance

def rawAuxiliaryLaw (F : SourceKernelFamily P) (n : ℕ) : Measure (P.ScoreRawHistory n):=
  implLaw P.scoreRawRow.fst P.scoreRawRow.condKernel 0
    (sourceRawAuxiliaryFamily P.config P.score P.score_measurable F.auxiliary)
    (initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le
      (P.parameters.gridCount d))) n

instance (F : SourceKernelFamily P) (n : ℕ) : IsProbabilityMeasure (P.rawAuxiliaryLaw F n):=by
  unfold rawAuxiliaryLaw
  infer_instance

set_option maxHeartbeats 800000 in
theorem raw_history_KL (F : SourceKernelFamily P) (n : ℕ) :
    klDiv (P.scoreRawExactLaw n) (P.rawAuxiliaryLaw F n)≤
      ENNReal.ofReal ((P.config.b-P.config.a)*P.esc^2/P.eta):=by
  let mu:=(initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le
    (P.parameters.gridCount d))).map (startTag (N:=P.parameters.gridCount d))
  let C:=exactComplete (Ω:=P.ScoreRawData) P.nativeExactRows
  let D:=implComplete (sourceRawAuxiliaryFamily (q:=P.parameters.selectorCount d) P.config P.score P.score_measurable F.auxiliary)
  let cost (i : ℕ) (p : P.ScoreRawHistory i×Draw (P.parameters.scaleCount d) P.ScoreRawData):=
    ENNReal.ofReal (1/P.eta)*P.scoreObserved i p
  have hc (i : ℕ) : Measurable (cost i):=measurable_const.mul (P.scoreObserved_measurable i)
  have H:=klDiv_sharedRecordingLaw_le mu
    (liftedRecording P.scoreRawRow.fst P.scoreRawRow.condKernel 0) C D cost hc (P.raw_completion_KL_ae F) n
  change klDiv (P.scoreRawExactLaw n) (P.rawAuxiliaryLaw F n)≤
    ∫⁻h,∑i : Fin n,ENNReal.ofReal (1/P.eta)*P.scoreObserved i.val
      (recordedAugmentation i.val n i.isLt h) ∂P.scoreRawExactLaw n at H
  simp_rw [←Finset.mul_sum] at H
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at H
  have heta:=P.heta
  calc
    _≤ENNReal.ofReal (1/P.eta)*ENNReal.ofReal ((P.config.b-P.config.a)*P.esc^2):=
      H.trans (mul_le_mul' le_rfl (P.raw_exact_score_budget n))
    _=_:=by rw [←ENNReal.ofReal_mul (by positivity)]; congr 1; ring

set_option maxHeartbeats 800000 in
theorem augmented_history_KL (F : SourceKernelFamily P) (n : ℕ) :
    klDiv
      (sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
        P.score P.score_measurable P.exactEndpointFamily
        ((Channel.outputLaw prior P.config.a).map (startTag (N:=P.parameters.gridCount d))) n)
      (sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
        P.score P.score_measurable F.auxiliary
        ((Channel.outputLaw prior P.config.a).map (startTag (N:=P.parameters.gridCount d))) n)≤
      ENNReal.ofReal ((P.config.b-P.config.a)*P.esc^2/P.eta):=by
  let mu:=initialMarginal (analyticPanelGridLaw prior P.hDprior P.moment P.heta.le P.comparisonTime.le
    (P.parameters.gridCount d))
  have hP:=sourceRaw_exactLaw_packed (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
    P.score P.score_measurable P.nativeExactRows mu n
  have hB:=sourceRaw_implLaw_packed (q:=P.parameters.selectorCount d) P.config P.comparisonTime P.gridSetup.count
    P.score P.score_measurable F.auxiliary mu n
  change (P.scoreRawExactLaw n).map (sourceRetainRecorded 0 n)=_ at hP
  change (P.rawAuxiliaryLaw F n).map (sourceRetainRecorded 0 n)=_ at hB
  have hinit : mu=Channel.outputLaw prior P.config.a:=
    analyticPanelGrid_initialMarginal prior P.hDprior P.moment P.heta.le P.comparisonTime.le P.gridSetup.count
  rw [hinit] at hP hB
  have H:=klDiv_map_le (P.scoreRawExactLaw n) (P.rawAuxiliaryLaw F n)
    (measurable_sourceRetainRecorded (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d)
      (Z:=X) (U:=P.ScoreRawData) 0 n)
  rw [hP,hB] at H
  exact H.trans (P.raw_history_KL F n)

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
