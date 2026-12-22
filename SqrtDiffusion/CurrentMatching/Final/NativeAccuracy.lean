import SqrtDiffusion.CurrentMatching.Final.SourceComparison
import SqrtDiffusion.CurrentMatching.Final.AnalysisInputs
import SqrtDiffusion.CurrentUpper.Count.ExactReadout

/-! Unconditional accuracy for the actual native source sampler. All
history, initialization and cap-readout suppliers are discharged here. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.CurrentMatching.Constants SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Digestion
variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

theorem source_sampler_rate (S : PrintedCalibration 4)
    (P : SqrtDiffusion.CurrentUpper.SourceSiteProblem S.final.common.source.source d prior)
    (hsc : 0≤P.esc)
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ)) :
    let p:=P.parameters
    let c:=P.config
    let hm:=(S.final.common.tuning.source.tuning.mesh P.heta P.heta_one).2.2.1
    let hr:=(S.final.common.tuning.source.tuning.mesh P.heta P.heta_one).2.2.2.1
    let A:=sourceNativeSampler c d (p.gridCount d) (p.scaleCount d) (p.selectorCount d)
      P.comparisonTime P.gridSetup.count hm hr
    let : IsProbabilityMeasure (A.outputLaw P.score):=A.outputProbability P.score P.score_measurable
    Real.sqrt (squaredHellinger (A.outputLaw P.score) (gaussianVarianceTarget prior P.delta))≤
      P.epsilon+(p.ell d)^3*P.esc/Real.sqrt P.eta := by
  apply source_sampler_rate_of_readout S P hsc hMoment
  have H:=P.exact_fullReadout_target_tv
    (P.config.cap (P.parameters.gridCount d) (P.parameters.scaleCount d))
  rw [totalVariationDistance_comm] at H
  exact H

theorem SamplerInputs.sampler_accuracy (I : SamplerInputs) (S : PrintedCalibration 4)
    (prior : Measure (EuclideanSpace ℝ (Fin I.d))) [IsProbabilityMeasure prior]
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (I.d:ℝ))
    (hIntrinsic : SqrtDiffusion.Channel.intrinsicDimension I.d I.delta prior.support≤I.ds)
    (score : ℝ → EuclideanSpace ℝ (Fin I.d) → EuclideanSpace ℝ (Fin I.d))
    (hs : Measurable (Function.uncurry score)) (esc : ℝ) (hsc : 0≤esc)
    (hRisk : HeatScoreRisk prior I.delta score esc) :
    let A:=I.sampler S
    let : IsProbabilityMeasure (A.outputLaw score):=A.outputProbability score hs
    Real.sqrt (squaredHellinger (A.outputLaw score) (gaussianVarianceTarget prior I.delta))≤
      I.epsilon+((I.parameters S).ell I.d)^3*esc/Real.sqrt I.eta ∧
    totalVariationDistance (A.outputLaw score) (gaussianVarianceTarget prior I.delta)≤
      I.epsilon+((I.parameters S).ell I.d)^3*esc/Real.sqrt I.eta := by
  intro A
  let : IsProbabilityMeasure (A.outputLaw score):=A.outputProbability score hs
  let P:=I.analysisProblem S prior hMoment hIntrinsic score hs esc hRisk
  have hH : Real.sqrt (squaredHellinger (A.outputLaw score) (gaussianVarianceTarget prior I.delta))≤
      I.epsilon+((I.parameters S).ell I.d)^3*esc/Real.sqrt I.eta :=
    source_sampler_rate S P hsc hMoment
  exact ⟨hH,(totalVariationDistance_le_sqrt_squaredHellinger _ _).trans hH⟩

end SqrtDiffusion.CurrentMatching.Final
