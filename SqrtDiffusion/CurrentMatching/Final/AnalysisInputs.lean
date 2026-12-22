import SqrtDiffusion.CurrentMatching.Final.UniformProgram

/-! Analysis data are supplied only after fixing the native sampler from its
public inputs. The original prior, score field and sharp error are retained. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.CurrentMatching.Constants SqrtDiffusion.CurrentUpper

def SamplerInputs.analysisProblem (I : SamplerInputs) (S : PrintedCalibration 4)
    (prior : Measure (EuclideanSpace ℝ (Fin I.d))) [IsProbabilityMeasure prior]
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (I.d:ℝ))
    (hIntrinsic : SqrtDiffusion.Channel.intrinsicDimension I.d I.delta prior.support≤I.ds)
    (score : ℝ → EuclideanSpace ℝ (Fin I.d) → EuclideanSpace ℝ (Fin I.d))
    (hs : Measurable (Function.uncurry score)) (esc : ℝ)
    (hRisk : SqrtDiffusion.Digestion.HeatScoreRisk prior I.delta score esc) :
    SourceSiteProblem S.final.common.source.source I.d prior where
  ds := I.ds
  epsilon := I.epsilon
  delta := I.delta
  eta := I.eta
  esc := esc
  Dprior := I.d
  hd := I.hd
  hds := I.hds
  hdsd := I.hdsd
  hepsilon := I.hepsilon
  hepsilon_one := I.hepsilon_one.le
  hdelta := I.hdelta
  hdelta_one := I.hdelta_one
  heta := I.heta
  heta_one := I.heta_one
  hDprior := Nat.cast_nonneg _
  moment := hMoment
  intrinsic := hIntrinsic
  score := score
  score_measurable := hs
  risk := hRisk
  site := 0
  live := (I.setup S).count

theorem SamplerInputs.analysis_parameters (I : SamplerInputs) (S : PrintedCalibration 4)
    (prior : Measure (EuclideanSpace ℝ (Fin I.d))) [IsProbabilityMeasure prior]
    (hMoment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (I.d:ℝ))
    (hIntrinsic : SqrtDiffusion.Channel.intrinsicDimension I.d I.delta prior.support≤I.ds)
    (score : ℝ → EuclideanSpace ℝ (Fin I.d) → EuclideanSpace ℝ (Fin I.d))
    (hs : Measurable (Function.uncurry score)) (esc : ℝ)
    (hRisk : SqrtDiffusion.Digestion.HeatScoreRisk prior I.delta score esc) :
    (I.analysisProblem S prior hMoment hIntrinsic score hs esc hRisk).parameters=I.parameters S := rfl

end SqrtDiffusion.CurrentMatching.Final
