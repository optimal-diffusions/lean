import SqrtDiffusion.CurrentUpper.SourceSiteKernelReceiver
import SqrtDiffusion.CurrentUpper.SourceCompletionTV
import SqrtDiffusion.CurrentUpper.SourceKernelProbability

/-! One actual auxiliary kernel family, fixed before all histories, has the
source local TV bound at every good augmented decision and zero padding loss. -/
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
local notation "X" => EuclideanSpace ℝ (Fin d)

structure SourceKernelFamily (P : SourceSiteProblem S d prior) where
  meshPositive : 0<P.config.m
  meshDegree : 2*P.config.r^2≤P.config.m
  auxiliary : Addr (P.parameters.gridCount d) (P.parameters.scaleCount d) →
    Kernel (SourceFiniteLabels d (P.config.Jp*P.config.m)) X
  markov : ∀ k,IsMarkovKernel (auxiliary k)
  identifies : ∀ s,∀ hs : s.val<P.parameters.gridCount d,∀ j,
    (P.atSite s hs).NativeIdentifies meshPositive meshDegree j (auxiliary (s,j))

instance {P : SourceSiteProblem S d prior} (F : SourceKernelFamily P)
    (k : Addr (P.parameters.gridCount d) (P.parameters.scaleCount d)) : IsMarkovKernel (F.auxiliary k):=F.markov k

instance sourceKernelFamily_markov {P : SourceSiteProblem S d prior} (F : SourceKernelFamily P) :
    ∀ k,IsMarkovKernel (F.auxiliary k):=F.markov

instance sourceFiniteAddressKernel_family_markov {N J : ℕ} (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) :
    ∀ k : Addr N J,IsMarkovKernel (sourceFiniteAddressKernel c hab hN hm hr score hs k):=
  fun k => sourceFiniteAddressKernel_markov c hab hN hm hr score hs k

set_option maxHeartbeats 800000 in
theorem exists_sourceKernelFamily (P : SourceSiteProblem S d prior) : Nonempty (SourceKernelFamily P) := by
  have hm : 0<P.config.m:=(S.source.source.tuning.mesh P.heta P.heta_one).2.2.1
  have hr : 2*P.config.r^2≤P.config.m:=(S.source.source.tuning.mesh P.heta P.heta_one).2.2.2.1
  obtain ⟨K,hK,hLaw⟩:=exists_sourceAuxiliaryFamily prior P.hDprior P.moment P.config P.gridSetup.time P.gridSetup.count
    hm hr P.heta P.score P.score_measurable
  exact ⟨⟨hm,hr,K,hK,fun s hs j => hLaw (s,j)⟩⟩

set_option maxHeartbeats 1600000 in
theorem SourceKernelFamily.good_completion_tv (T : SourceDriftCalibration)
    (P : SourceSiteProblem T.source d prior) (F : SourceKernelFamily P) (v : P.AugmentedInput) (hv : v∈P.augmentedGood) :
    totalVariationDistance
      (SourceAugmented.completion P.config P.gridSetup.time P.gridSetup.count P.score P.score_measurable F.auxiliary v)
      (SourceAugmented.completion P.config P.gridSetup.time P.gridSetup.count P.score P.score_measurable
        (sourceFiniteAddressKernel P.config P.gridSetup.time P.gridSetup.count F.meshPositive F.meshDegree P.score P.score_measurable) v)≤
      (2:ℝ)^(1-P.parameters.ell d) := by
  by_cases hs : v.1.1.val<P.parameters.gridCount d
  · let Q:=P.atSite v.1.1 hs
    let data : Q.Data:=(v.1.2,v.2)
    have hgood : Q.Good data:=(P.augmentedGood_live v hs).mp hv
    have hLocal:=sourceGoodSite_native_kernel_step T Q F.meshPositive F.meshDegree F.auxiliary
      (F.identifies v.1.1 hs) data hgood
    have hContract:=SourceAugmented.completion_live_tv_le P.config P.gridSetup.time P.gridSetup.count P.score P.score_measurable
      F.auxiliary (sourceFiniteAddressKernel P.config P.gridSetup.time P.gridSetup.count F.meshPositive F.meshDegree P.score P.score_measurable) v hs
    exact hContract.trans hLocal
  · exact (SourceAugmented.completion_terminal_tv P.config P.gridSetup.time P.gridSetup.count P.score P.score_measurable F.auxiliary
      (sourceFiniteAddressKernel P.config P.gridSetup.time P.gridSetup.count F.meshPositive F.meshDegree P.score P.score_measurable) v hs).le.trans
        (Real.rpow_nonneg (by norm_num) _)

end SqrtDiffusion.CurrentUpper
