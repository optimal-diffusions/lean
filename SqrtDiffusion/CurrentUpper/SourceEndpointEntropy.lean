import SqrtDiffusion.CurrentUpper.SourceHistoryKL
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferKernel

/-! Conditional entropy of the actual selected auxiliary and exact endpoint
laws. The common deterministic site tag preserves KL exactly. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]

private theorem klDiv_map_tag (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (a : A) :
    klDiv (P.map (Prod.mk a)) (Q.map (Prod.mk a))=klDiv P Q:=by
  apply le_antisymm (klDiv_map_le _ _ measurable_prodMk_left)
  have H:=klDiv_map_le (P.map (Prod.mk a)) (Q.map (Prod.mk a)) measurable_snd
  rw [Measure.map_map measurable_snd measurable_prodMk_left,
    Measure.map_map measurable_snd measurable_prodMk_left] at H
  change klDiv (P.map id) (Q.map id)≤_ at H
  simpa only [Measure.map_id] using H

namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def endpointEntropy (F : SourceKernelFamily P) (v : P.AugmentedInput) : ℝ≥0∞:=
  klDiv (SourceAugmented.completion P.config P.comparisonTime P.gridSetup.count P.score P.score_measurable P.exactEndpointFamily v)
    (SourceAugmented.completion P.config P.comparisonTime P.gridSetup.count P.score P.score_measurable F.auxiliary v)

theorem endpointEntropy_measurable (F : SourceKernelFamily P) : Measurable (P.endpointEntropy F):=
  SqrtDiffusion.Simulation.CCDR.fors_measurable_kl_conditional _ _

theorem endpointEntropy_terminal (F : SourceKernelFamily P) (v : P.AugmentedInput)
    (hv : ¬v.1.1.val<P.parameters.gridCount d) : P.endpointEntropy F v=0:=by
  unfold endpointEntropy
  rw [SourceAugmented.completion_terminal _ _ _ _ _ _ _ hv,
    SourceAugmented.completion_terminal _ _ _ _ _ _ _ hv,klDiv_self]

theorem endpointEntropy_live (F : SourceKernelFamily P) (v : P.AugmentedInput)
    (hv : v.1.1.val<P.parameters.gridCount d) :
    P.endpointEntropy F v=
      klDiv (P.exactEndpointFamily (sourceAugmentedLabels P.config P.score v).1 (sourceAugmentedLabels P.config P.score v).2)
        (F.auxiliary (sourceAugmentedLabels P.config P.score v).1 (sourceAugmentedLabels P.config P.score v).2):=by
  have law (Q : Addr (P.parameters.gridCount d) (P.parameters.scaleCount d) →
      Kernel (SourceFiniteLabels d (P.config.Jp*P.config.m)) (EuclideanSpace ℝ (Fin d))) [∀k,IsMarkovKernel (Q k)] :
      SourceAugmented.completion P.config P.comparisonTime P.gridSetup.count P.score P.score_measurable Q v=
        (Q (sourceAugmentedLabels P.config P.score v).1 (sourceAugmentedLabels P.config P.score v).2).map
          (Prod.mk (nextSite v.1.1 (sourceAugmentedLabels P.config P.score v).1.2)):=by
    rw [SourceAugmented.completion_eq_paddedLookup,paddedCompletion_active _ _ hv,implementedLookup_apply]
    rfl
  unfold endpointEntropy
  rw [law P.exactEndpointFamily,law F.auxiliary]
  exact klDiv_map_tag _ _ _

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
