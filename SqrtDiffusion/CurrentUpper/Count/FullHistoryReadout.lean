import SqrtDiffusion.CurrentUpper.Count.RetainedPrefix
import SqrtDiffusion.CurrentUpper.Count.AugmentedTerminal
import SqrtDiffusion.CurrentUpper.SourceAugmentedHistory

/-! One common full-grid capped readout, equal to the actual native output for every cap regime. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.Count
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def fullHistoryReadout (c : ProgramConfig) (cap : ℕ) (h : SourceFullHistory c d N J q) : X:=
  c.nativeReadout (retainedIncoming h (min cap N))

theorem measurable_fullHistoryReadout (c : ProgramConfig) (cap : ℕ) :
    Measurable (fullHistoryReadout (d:=d) (N:=N) (J:=J) (q:=q) c cap):=
  c.nativeReadout_measurable.comp (measurable_retainedIncoming (min cap N))

theorem fullHistoryReadout_above_grid (c : ProgramConfig) {cap : ℕ} (hc : N≤cap) :
    fullHistoryReadout (d:=d) (N:=N) (J:=J) (q:=q) c cap=fullHistoryReadout c N := by
  unfold fullHistoryReadout
  rw [min_eq_right hc,min_self]

theorem fullHistoryReadout_current (c : ProgramConfig) {cap : ℕ} (hc : N≤cap)
    (h : SourceFullHistory c d N J q) (hLength : retainedLength h=N) (hCons : RetainedConsistent h) :
    fullHistoryReadout c cap h=c.nativeReadout (retainedCurrent h) := by
  unfold fullHistoryReadout
  rw [min_eq_right hc]
  have he:=hCons
  rw [RetainedConsistent,hLength] at he
  rw [he]

theorem sourceAugmentedHistory_fullReadout (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (Q k)]
    (mu : Measure X) [IsProbabilityMeasure mu] (cap : ℕ) :
    (sourceAugmentedHistoryLaw (q:=q) c hab hN score hs Q (mu.map (startTag (N:=N))) N).map
      (fullHistoryReadout c cap)=
      ((mu.map (startTag (N:=N))).bind (augmentedState (q:=q) c hab hN score hs Q^cap)).map c.nativeReadout := by
  have hPrefix:=retainedPrefixLaw_map_incoming (SourceAugmented.decision (d:=d) (N:=N) (J:=J) (q:=q) c)
    (SourceAugmented.completion c hab hN score hs Q) 0 (mu.map (startTag (N:=N))) (min_le_right cap N)
  change (sourceAugmentedHistoryLaw (q:=q) c hab hN score hs Q (mu.map (startTag (N:=N))) N).map
    (fun h => retainedIncoming h (min cap N))=
      (mu.map (startTag (N:=N))).bind (augmentedState (q:=q) c hab hN score hs Q^(min cap N)) at hPrefix
  change (sourceAugmentedHistoryLaw (q:=q) c hab hN score hs Q (mu.map (startTag (N:=N))) N).map
    (c.nativeReadout ∘ (fun h => retainedIncoming h (min cap N)))=_
  rw [←Measure.map_map c.nativeReadout_measurable (measurable_retainedIncoming _),hPrefix]
  by_cases hc : cap≤N
  · rw [min_eq_left hc]
  · rw [min_eq_right (Nat.le_of_lt (lt_of_not_ge hc)),
      augmentedState_after_grid c hab hN score hs Q mu (Nat.le_of_lt (lt_of_not_ge hc))]

theorem sourceNativeSampler_full_grid_outputLaw (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    (sourceNativeSampler c d N J q hab hN hm hr).outputLaw score=
      (sourceAugmentedHistoryLaw (q:=q) c hab hN score hs
        (sourceFiniteAddressKernel (J:=J) c hab hN hm hr score hs)
        ((stdGaussian X).map (startTag (N:=N))) N).map (fullHistoryReadout c (c.cap N J)) := by
  rw [sourceNativeSampler_fullHistory_outputLaw]
  have hCurrent:=retainedHistoryMeasure_readout ((stdGaussian X).map (startTag (N:=N)))
    (SourceAugmented.decision (d:=d) (N:=N) (J:=J) (q:=q) c)
    (SourceAugmented.completion c hab hN score hs (sourceFiniteAddressKernel c hab hN hm hr score hs))
    0 (c.cap N J) c.nativeReadout c.nativeReadout_measurable
  exact hCurrent.trans (sourceAugmentedHistory_fullReadout c hab hN score hs
    (sourceFiniteAddressKernel c hab hN hm hr score hs) (stdGaussian X) (c.cap N J)).symm

end SqrtDiffusion.CurrentUpper.Count
