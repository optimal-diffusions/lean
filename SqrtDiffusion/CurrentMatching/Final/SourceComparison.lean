import SqrtDiffusion.CurrentMatching.Final.SourceRate
import SqrtDiffusion.CurrentMatching.Final.SharpGrid
import SqrtDiffusion.CurrentMatching.Initialization.FullGridReadout
import SqrtDiffusion.CurrentUpper.SourceHistoryKL
import SqrtDiffusion.CurrentUpper.SourceHistoryComparison

/-! Actual source histories close every comparison supplier except the
independent physical capped-readout/target coupling, supplied explicitly. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.CurrentMatching.Constants SqrtDiffusion.CurrentMatching.Initialization
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Digestion
variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem source_sampler_rate_of_readout (S : PrintedCalibration 4)
    (P : SqrtDiffusion.CurrentUpper.SourceSiteProblem S.final.common.source.source d prior)
    (hsc : 0≤P.esc)
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ))
    (hCap : let N:=P.parameters.gridCount d
      let J:=P.parameters.scaleCount d
      let q:=P.parameters.selectorCount d
      let exactLaw:=sourceAugmentedHistoryLaw (q:=q) P.config P.comparisonTime P.gridSetup.count
        P.score P.score_measurable P.exactEndpointFamily
        ((SqrtDiffusion.Channel.outputLaw prior P.config.a).map (startTag (N:=N))) N
      totalVariationDistance (exactLaw.map (Count.fullHistoryReadout P.config (P.config.cap N J)))
        (gaussianVarianceTarget prior P.delta)≤P.physicalLaw.real (P.comparisonTimeout 0)) :
    let p:=P.parameters
    let c:=P.config
    let hm:=(S.final.common.tuning.source.tuning.mesh P.heta P.heta_one).2.2.1
    let hr:=(S.final.common.tuning.source.tuning.mesh P.heta P.heta_one).2.2.2.1
    let A:=sourceNativeSampler c d (p.gridCount d) (p.scaleCount d) (p.selectorCount d)
      P.comparisonTime P.gridSetup.count hm hr
    let : IsProbabilityMeasure (A.outputLaw P.score):=A.outputProbability P.score P.score_measurable
    Real.sqrt (squaredHellinger (A.outputLaw P.score) (gaussianVarianceTarget prior P.delta))≤
      P.epsilon+(p.ell d)^3*P.esc/Real.sqrt P.eta := by
  intro p c hm hr A
  let : IsProbabilityMeasure (A.outputLaw P.score):=A.outputProbability P.score P.score_measurable
  obtain ⟨F⟩ := exists_sourceKernelFamily P
  let N:=p.gridCount d
  let J:=p.scaleCount d
  let q:=p.selectorCount d
  let mu:=SqrtDiffusion.Channel.outputLaw prior c.a
  have hTag : Measurable (startTag (N:=N) (Z:=X)) := by unfold startTag; fun_prop
  let : IsProbabilityMeasure (mu.map (startTag (N:=N))):=
    (Measure.isProbabilityMeasure_map_iff hTag.aemeasurable).mpr inferInstance
  let H:=SourceFullHistory c d N J q
  let exactLaw:=sourceAugmentedHistoryLaw (q:=q) c P.comparisonTime P.gridSetup.count
    P.score P.score_measurable P.exactEndpointFamily (mu.map (startTag (N:=N))) N
  let auxLaw:=sourceAugmentedHistoryLaw (q:=q) c P.comparisonTime P.gridSetup.count
    P.score P.score_measurable F.auxiliary (mu.map (startTag (N:=N))) N
  let Kquery : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X:=
    sourceFiniteAddressKernel (J:=J) c P.comparisonTime P.gridSetup.count hm hr P.score P.score_measurable
  let : ∀ k,IsMarkovKernel (Kquery k):=fun k =>
    sourceFiniteAddressKernel_markov c P.comparisonTime P.gridSetup.count hm hr P.score P.score_measurable k
  let queryLaw:=sourceAugmentedHistoryLaw (q:=q) c P.comparisonTime P.gridSetup.count
    P.score P.score_measurable Kquery
    (mu.map (startTag (N:=N))) N
  let read : H → X:=Count.fullHistoryReadout c (c.cap N J)
  have hread : Measurable read:=Count.measurable_fullHistoryReadout c (c.cap N J)
  let bad : Set H:={h | ¬RetainedAllGood P.augmentedGood h}
  have hKL:=P.augmented_history_KL F N
  have hTV:=sourceHistory_tv_le S.final.common.source P F (mu.map (startTag (N:=N))) N
  have hBad:=SourceSiteProblem.exact_history_bad_sharp P N
  have hTimeout:=SourceSiteProblem.timeout_sharp P 0
  have hCap' := hCap.trans hTimeout
  have hInit := (sourceNative_fullGrid_initialization p P.hd P.hepsilon prior hMoment
    P.comparisonTime P.gridSetup.count hm hr P.score P.score_measurable (J:=J) (q:=q)).2
  apply source_capped_rate S P hsc exactLaw auxLaw queryLaw (A.outputLaw P.score)
    (gaussianVarianceTarget prior P.delta) read hread bad hKL hTV
  · simpa only [SqrtDiffusion.CurrentUpper.SourceSiteProblem.comparisonGridScore,Nat.cast_add,Nat.cast_one] using hBad
  · simpa only [SqrtDiffusion.CurrentUpper.SourceSiteProblem.comparisonGridScore,
      SqrtDiffusion.CurrentUpper.SourceSiteProblem.comparisonCountNumeric,Nat.cast_add,Nat.cast_one,neg_mul] using hCap'
  · exact hInit

end SqrtDiffusion.CurrentMatching.Final
