import SqrtDiffusion.CurrentMatching.Initialization.NativeReceipt
import SqrtDiffusion.CurrentUpper.Count.FullHistoryReadout

/-! Initialization on the common full fine-grid history. The same prefix
readout treats caps below, equal to, and above the number of fine cells. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Initialization
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Execution
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceFullGridReadoutLaw (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (μ : Measure X) : Measure X :=
  (sourceAugmentedHistoryLaw (q:=q) c hab hN score hs Q
    (μ.map (startTag (N:=N))) N).map (Count.fullHistoryReadout c (c.cap N J))

instance sourceFullGridReadoutLaw_probability (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sourceFullGridReadoutLaw (q:=q) c hab hN score hs Q μ) := by
  have hTag : Measurable (startTag (N:=N) (Z:=X)) := by unfold startTag; fun_prop
  let : IsProbabilityMeasure (μ.map (startTag (N:=N))) :=
    (Measure.isProbabilityMeasure_map_iff hTag.aemeasurable).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff
    (Count.measurable_fullHistoryReadout c (c.cap N J)).aemeasurable).mpr inferInstance

theorem sourceNativeSampler_eq_fullGridReadout (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    (sourceNativeSampler c d N J q hab hN hm hr).outputLaw score=
      sourceFullGridReadoutLaw (q:=q) c hab hN score hs
        (sourceFiniteAddressKernel (J:=J) c hab hN hm hr score hs) (stdGaussian X) :=
  Count.sourceNativeSampler_full_grid_outputLaw c hab hN hm hr score hs

theorem sourceFullGrid_initial_kl (p : Parameters) (hd : 1≤d) (hε : 0<p.epsilon)
    (prior : Measure X) [IsProbabilityMeasure prior]
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ))
    (hab : (p.config d).a<(p.config d).b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d ((p.config d).Jp*(p.config d).m)) X)
    [∀ k,IsMarkovKernel (Q k)] :
    klDiv (sourceFullGridReadoutLaw (q:=q) (p.config d) hab hN score hs Q
      (SqrtDiffusion.Channel.outputLaw prior (p.config d).a))
      (sourceFullGridReadoutLaw (q:=q) (p.config d) hab hN score hs Q (stdGaussian X))≤
        ENNReal.ofReal (p.epsilon^2/8) :=
  (source_history_readout_initial_kl_le _ hab hN score hs Q _ _ N
    (Count.fullHistoryReadout (p.config d) ((p.config d).cap N J))
    (Count.measurable_fullHistoryReadout _ _)).trans (initial_kl prior p hd hε hMoment)

theorem sourceNative_fullGrid_initialization (p : Parameters) (hd : 1≤d) (hε : 0<p.epsilon)
    (prior : Measure X) [IsProbabilityMeasure prior]
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ))
    (hab : (p.config d).a<(p.config d).b) (hN : 0<N)
    (hm : 0<(p.config d).m) (hr : 2*(p.config d).r^2≤(p.config d).m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    let c := p.config d
    let comparison := sourceFullGridReadoutLaw (q:=q) c hab hN score hs
      (sourceFiniteAddressKernel (J:=J) c hab hN hm hr score hs)
      (SqrtDiffusion.Channel.outputLaw prior c.a)
    let : IsProbabilityMeasure ((sourceNativeSampler c d N J q hab hN hm hr).outputLaw score) :=
      (sourceNativeSampler c d N J q hab hN hm hr).outputProbability score hs
    klDiv comparison ((sourceNativeSampler c d N J q hab hN hm hr).outputLaw score)≤
      ENNReal.ofReal (p.epsilon^2/8) ∧
    Real.sqrt (squaredHellinger ((sourceNativeSampler c d N J q hab hN hm hr).outputLaw score)
      comparison)≤p.epsilon/Real.sqrt 8 := by
  intro c comparison
  let : IsProbabilityMeasure ((sourceNativeSampler c d N J q hab hN hm hr).outputLaw score) :=
    (sourceNativeSampler c d N J q hab hN hm hr).outputProbability score hs
  have hKL := sourceFullGrid_initial_kl p hd hε prior hMoment hab hN score hs
    (sourceFiniteAddressKernel (J:=J) c hab hN hm hr score hs) (q:=q)
  have H := initialization_distance_bounds _ _ (p.epsilon^2/8) (by positivity) hKL
  have hRoot : Real.sqrt (p.epsilon^2/8)=p.epsilon/Real.sqrt 8 := by
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hε.le]
  have hDistance := (Real.sqrt_le_sqrt H.2.1).trans_eq hRoot
  rw [squaredHellinger_comm] at hDistance
  refine ⟨?_,?_⟩
  · simpa only [sourceNativeSampler_eq_fullGridReadout c hab hN hm hr score hs] using hKL
  · simpa only [sourceNativeSampler_eq_fullGridReadout c hab hN hm hr score hs] using hDistance

end SqrtDiffusion.CurrentMatching.Initialization
