import SqrtDiffusion.CurrentMatching.Initialization.CappedReadout

/-! Actual native source sampler initialization, on its full history and
capped output. Its comparison changes only the starting vector distribution. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Initialization
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Execution
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem source_history_initial_kl (p : Parameters) (hd : 1≤d) (hε : 0<p.epsilon)
    (prior : Measure X) [IsProbabilityMeasure prior]
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ))
    (hab : (p.config d).a<(p.config d).b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d ((p.config d).Jp*(p.config d).m)) X)
    [∀ k,IsMarkovKernel (Q k)] (n : ℕ) :
    klDiv (sourceAugmentedHistoryLaw (q:=q) (p.config d) hab hN score hs Q
      ((SqrtDiffusion.Channel.outputLaw prior (p.config d).a).map (startTag (N:=N))) n)
      (sourceAugmentedHistoryLaw (q:=q) (p.config d) hab hN score hs Q
        ((stdGaussian X).map (startTag (N:=N))) n)≤ENNReal.ofReal (p.epsilon^2/8) :=
  (source_history_initial_kl_le _ hab hN score hs Q _ _ n).trans (initial_kl prior p hd hε hMoment)

theorem sourceNative_initialization_bounds (p : Parameters) (hd : 1≤d) (hε : 0<p.epsilon)
    (prior : Measure X) [IsProbabilityMeasure prior]
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ))
    (hab : (p.config d).a<(p.config d).b) (hN : 0<N)
    (hm : 0<(p.config d).m) (hr : 2*(p.config d).r^2≤(p.config d).m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    let c := p.config d
    let comparison := sourceCappedReadoutLaw (q:=q) c hab hN score hs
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
  have hKL := sourceCappedReadoutLaw_initial_kl p hd hε prior hMoment hab hN score hs
    (sourceFiniteAddressKernel (J:=J) c hab hN hm hr score hs) (q:=q)
  have H := initialization_distance_bounds _ _ (p.epsilon^2/8) (by positivity) hKL
  have hRoot : Real.sqrt (p.epsilon^2/8)=p.epsilon/Real.sqrt 8 := by
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hε.le]
  have hDistance := (Real.sqrt_le_sqrt H.2.1).trans_eq hRoot
  rw [squaredHellinger_comm] at hDistance
  refine ⟨?_,?_⟩
  · simpa only [sourceNativeSampler_eq_cappedReadout c hab hN hm hr score hs] using hKL
  · simpa only [sourceNativeSampler_eq_cappedReadout c hab hN hm hr score hs] using hDistance

end SqrtDiffusion.CurrentMatching.Initialization
