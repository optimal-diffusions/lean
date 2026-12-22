import SqrtDiffusion.CurrentMatching.Initialization.HistoryTransfer

/-! Initialization comparison for the actual source capped readout, retaining
the same endpoint kernels and the same timeout convention under both laws. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Initialization
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Execution
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceCappedReadoutLaw (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (μ : Measure X) : Measure X :=
  (sourceAugmentedHistoryLaw (q:=q) c hab hN score hs Q
    (μ.map (startTag (N:=N))) (c.cap N J)).map (c.nativeReadout ∘ retainedCurrent)

instance sourceCappedReadoutLaw_probability (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sourceCappedReadoutLaw (q:=q) c hab hN score hs Q μ) := by
  have hTag : Measurable (startTag (N:=N) (Z:=X)) := by unfold startTag; fun_prop
  let : IsProbabilityMeasure (μ.map (startTag (N:=N))) :=
    (Measure.isProbabilityMeasure_map_iff hTag.aemeasurable).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    (c.nativeReadout_measurable.comp measurable_retainedCurrent).aemeasurable).mpr inferInstance

theorem sourceCappedReadoutLaw_kl_le (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (sourceCappedReadoutLaw (q:=q) c hab hN score hs Q μ)
      (sourceCappedReadoutLaw (q:=q) c hab hN score hs Q ν)≤klDiv μ ν :=
  source_history_readout_initial_kl_le c hab hN score hs Q μ ν (c.cap N J)
    (c.nativeReadout ∘ retainedCurrent) (c.nativeReadout_measurable.comp measurable_retainedCurrent)

/-- This is the literal executable source output, with no new stopping or
default-output convention introduced for the initialization comparison. -/
theorem sourceNativeSampler_eq_cappedReadout (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    (sourceNativeSampler c d N J q hab hN hm hr).outputLaw score=
      sourceCappedReadoutLaw (q:=q) c hab hN score hs
        (sourceFiniteAddressKernel (J:=J) c hab hN hm hr score hs) (stdGaussian X) :=
  sourceNativeSampler_fullHistory_outputLaw c hab hN hm hr score hs

theorem sourceCappedReadoutLaw_initial_kl (p : Parameters) (hd : 1≤d) (hε : 0<p.epsilon)
    (prior : Measure X) [IsProbabilityMeasure prior]
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ))
    (hab : (p.config d).a<(p.config d).b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d ((p.config d).Jp*(p.config d).m)) X)
    [∀ k,IsMarkovKernel (Q k)] :
    klDiv (sourceCappedReadoutLaw (q:=q) (p.config d) hab hN score hs Q
      (SqrtDiffusion.Channel.outputLaw prior (p.config d).a))
      (sourceCappedReadoutLaw (q:=q) (p.config d) hab hN score hs Q (stdGaussian X))≤
        ENNReal.ofReal (p.epsilon^2/8) :=
  (sourceCappedReadoutLaw_kl_le _ hab hN score hs Q _ _).trans (initial_kl prior p hd hε hMoment)

end SqrtDiffusion.CurrentMatching.Initialization
