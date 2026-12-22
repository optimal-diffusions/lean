import SqrtDiffusion.CurrentUpper.SourceNativeAugmentedLaw
import SqrtDiffusion.CurrentUpper.RetainedHistoryMeasure

/-! The actual raw sampler is a readout of the common full augmented
history. Changing the initial law or the endpoint family preserves this
history space and the deterministic cap map. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

abbrev SourceFullHistory (c : ProgramConfig) (d N J q : ℕ):=
  RetainedHistory (State N (EuclideanSpace ℝ (Fin d))) (SourceAugmentedNoise d J q (c.Jp*c.m))

def sourceAugmentedHistoryLaw (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (mu : Measure (State N X)) (n : ℕ) : Measure (SourceFullHistory c d N J q):=
  (mu.map (retainedStart (0 : SourceAugmentedNoise d J q (c.Jp*c.m) × State N X))).bind
    (decisionKernel (retainedDecision (SourceAugmented.decision c))
      (retainedCompletion (SourceAugmented.completion c hab hN score hs Q))^n)

instance (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (mu : Measure (State N X)) [IsProbabilityMeasure mu] (n : ℕ) :
    IsProbabilityMeasure (sourceAugmentedHistoryLaw (N:=N) (J:=J) (q:=q) c hab hN score hs Q mu n):=by
  unfold sourceAugmentedHistoryLaw
  have : IsProbabilityMeasure (mu.map (retainedStart (0 : SourceAugmentedNoise d J q (c.Jp*c.m) × State N X))):=
    (Measure.isProbabilityMeasure_map_iff (measurable_retainedStart _).aemeasurable).mpr inferInstance
  infer_instance

theorem sourceNativeSampler_fullHistory_outputLaw (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    (sourceNativeSampler c d N J q hab hN hm hr).outputLaw score=
      (sourceAugmentedHistoryLaw (N:=N) (J:=J) (q:=q) c hab hN score hs (sourceFiniteAddressKernel (J:=J) c hab hN hm hr score hs)
        ((stdGaussian X).map (startTag (N:=N))) (c.cap N J)).map (c.nativeReadout ∘ retainedCurrent) := by
  rw [sourceNativeSampler_augmented_outputLaw]
  exact (retainedHistoryMeasure_readout ((stdGaussian X).map (startTag (N:=N)))
    (SourceAugmented.decision c) (SourceAugmented.completion c hab hN score hs
      (sourceFiniteAddressKernel (J:=J) c hab hN hm hr score hs)) 0 (c.cap N J) c.nativeReadout c.nativeReadout_measurable).symm

end SqrtDiffusion.CurrentUpper
