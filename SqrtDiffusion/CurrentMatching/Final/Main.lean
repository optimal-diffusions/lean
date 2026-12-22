import SqrtDiffusion.CurrentMatching.Final.NativeAccuracy

/-! The literal source theorem with one set of constants before all inputs
and one actual counted sampler before the unknown prior and score field. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.CurrentMatching.Constants SqrtDiffusion.Digestion
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding.SinglePath

theorem exists_uniform_source_sampler :
    ∃ S : PrintedCalibration 4,
      ∀ (d : ℕ) (hd : 1≤d) (ds ε δ eta : ℝ) (hds : 1≤ds) (hdsd : ds≤d)
        (hε : 0<ε) (hε1 : ε<1) (hδ : 0<δ) (hδ1 : δ≤1) (heta : 0<eta) (heta1 : eta≤1),
      let I : SamplerInputs:=⟨d,hd,ds,hds,hdsd,ε,hε,hε1,δ,hδ,hδ1,eta,heta,heta1⟩
      let p:=I.parameters S
      ∃ A : CountedSampler d,
        (let : MeasurableSpace A.Tape:=A.tapeMeasurable;
          DiffusionLower.Companion.ProgramMeasurability.FamilyMeasurable A.program 0) ∧
        (∀ (w : A.Tape) {y : EuclideanSpace ℝ (Fin d)} {tr : List (ScoreEvent (Fin d))},
          Replies (A.program w) y tr →
          (tr.length:ℝ)≤(1/2:ℝ)*(p.ell d)^6*(Real.sqrt ds+eta*ds) ∧
            ∀ e∈tr,δ≤e.1.variance) ∧
        (∀ (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior],
          (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ) →
          SqrtDiffusion.Channel.intrinsicDimension d δ prior.support≤ds →
          ∀ (esc : ℝ), 0≤esc →
          ∀ (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (hs : Measurable (Function.uncurry score)),
          HeatScoreRisk prior δ score esc →
          let : IsProbabilityMeasure (A.outputLaw score):=A.outputProbability score hs
          Real.sqrt (squaredHellinger (gaussianVarianceTarget prior δ) (A.outputLaw score))≤
            ε+(p.ell d)^3*esc/Real.sqrt eta ∧
          totalVariationDistance (gaussianVarianceTarget prior δ) (A.outputLaw score)≤
            ε+(p.ell d)^3*esc/Real.sqrt eta) := by
  obtain ⟨S⟩:=exists_printedCalibration (4:ℝ)
  refine ⟨S,?_⟩
  intro d hd ds ε δ eta hds hdsd hε hε1 hδ hδ1 heta heta1 I p
  refine ⟨I.sampler S,I.sampler_family S,?_,?_⟩
  · intro w y tr ht
    exact I.sampler_trace S w ht
  · intro prior hProb hMoment hIntrinsic esc hsc score hs hRisk
    let A:=I.sampler S
    let : IsProbabilityMeasure (A.outputLaw score):=A.outputProbability score hs
    have H:=I.sampler_accuracy S prior hMoment hIntrinsic score hs esc hsc hRisk
    refine ⟨?_,?_⟩
    · have hH : Real.sqrt (squaredHellinger (A.outputLaw score) (gaussianVarianceTarget prior δ))≤
          ε+(p.ell d)^3*esc/Real.sqrt eta := H.1
      rwa [squaredHellinger_comm] at hH
    · have hTV : totalVariationDistance (A.outputLaw score) (gaussianVarianceTarget prior δ)≤
          ε+(p.ell d)^3*esc/Real.sqrt eta := H.2
      rwa [totalVariationDistance_comm] at hTV

end SqrtDiffusion.CurrentMatching.Final
