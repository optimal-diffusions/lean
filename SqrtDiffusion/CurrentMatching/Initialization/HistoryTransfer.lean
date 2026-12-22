import SqrtDiffusion.CurrentMatching.Initialization.InitialLaw
import SqrtDiffusion.CurrentUpper.SourceAugmentedHistory

/-! Initialization entropy passes through the same finite source history and
the same capped readout. The initial law is the only changed component. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Initialization
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem source_history_initial_kl_le (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    klDiv (sourceAugmentedHistoryLaw (q:=q) c hab hN score hs Q (μ.map (startTag (N:=N))) n)
      (sourceAugmentedHistoryLaw (q:=q) c hab hN score hs Q (ν.map (startTag (N:=N))) n)≤klDiv μ ν := by
  have hTag : Measurable (startTag (N:=N) (Z:=X)) := by unfold startTag; fun_prop
  let pad : SourceAugmentedNoise d J q (c.Jp*c.m) × State N X := 0
  let F := retainedStart pad
  have hF : Measurable F := measurable_retainedStart pad
  let K := decisionKernel (retainedDecision (SourceAugmented.decision (q:=q) c))
    (retainedCompletion (SourceAugmented.completion (q:=q) c hab hN score hs Q))^n
  let μ₀ := (μ.map (startTag (N:=N))).map F
  let ν₀ := (ν.map (startTag (N:=N))).map F
  let : IsProbabilityMeasure μ₀ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr
    ((Measure.isProbabilityMeasure_map_iff hTag.aemeasurable).mpr inferInstance)
  let : IsProbabilityMeasure ν₀ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr
    ((Measure.isProbabilityMeasure_map_iff hTag.aemeasurable).mpr inferInstance)
  have H := klDiv_comp_right_le μ₀ ν₀ K
  have H' := (klDiv_map_le (μ.map (startTag (N:=N))) (ν.map (startTag (N:=N))) hF).trans
    (klDiv_map_le μ ν hTag)
  exact H.trans H'

theorem source_history_readout_initial_kl_le {Y : Type*} [MeasurableSpace Y]
    (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ)
    (read : SourceFullHistory c d N J q → Y) (hread : Measurable read) :
    klDiv ((sourceAugmentedHistoryLaw (q:=q) c hab hN score hs Q (μ.map (startTag (N:=N))) n).map read)
      ((sourceAugmentedHistoryLaw (q:=q) c hab hN score hs Q (ν.map (startTag (N:=N))) n).map read)≤klDiv μ ν :=
  (klDiv_map_le _ _ hread).trans (source_history_initial_kl_le c hab hN score hs Q μ ν n)

end SqrtDiffusion.CurrentMatching.Initialization
