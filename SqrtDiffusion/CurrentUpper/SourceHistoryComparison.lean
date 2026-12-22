import SqrtDiffusion.CurrentUpper.SourceKernelFamily
import SqrtDiffusion.CurrentUpper.SourceAugmentedHistory
import SqrtDiffusion.CurrentUpper.RetainedHistoryTV

/-! The literal native and auxiliary samplers on their common augmented
history. There is one auxiliary bad-history term; the native sampler is
left unchanged on bad decisions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
local notation "X" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 800000 in
theorem sourceHistory_tv_le (S : SourceDriftCalibration) (P : SourceSiteProblem S.source d prior)
    (F : SourceKernelFamily P) (mu : Measure (State (P.parameters.gridCount d) X))
    [IsProbabilityMeasure mu] (n : ℕ) :
    totalVariationDistance
      (sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config P.gridSetup.time P.gridSetup.count
        P.score P.score_measurable F.auxiliary mu n)
      (sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config P.gridSetup.time P.gridSetup.count
        P.score P.score_measurable
        (sourceFiniteAddressKernel P.config P.gridSetup.time P.gridSetup.count F.meshPositive F.meshDegree P.score P.score_measurable) mu n)≤
      (n:ℝ)*(2:ℝ)^(1-P.parameters.ell d)+
        (sourceAugmentedHistoryLaw (q:=P.parameters.selectorCount d) P.config P.gridSetup.time P.gridSetup.count
          P.score P.score_measurable F.auxiliary mu n).real
          {h | ¬RetainedAllGood P.augmentedGood h} := by
  exact retainedHistory_tv_le mu (SourceAugmented.decision P.config)
    (SourceAugmented.completion P.config P.gridSetup.time P.gridSetup.count P.score P.score_measurable F.auxiliary)
    (SourceAugmented.completion P.config P.gridSetup.time P.gridSetup.count P.score P.score_measurable
      (sourceFiniteAddressKernel P.config P.gridSetup.time P.gridSetup.count F.meshPositive F.meshDegree P.score P.score_measurable))
    P.augmentedGood_measurable 0 n (Real.rpow_nonneg (by norm_num) _)
    (F.good_completion_tv S P)

end SqrtDiffusion.CurrentUpper
