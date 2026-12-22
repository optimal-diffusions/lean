import SqrtDiffusion.CurrentMatching.Final.Main

/-! Source-shaped final statement: the same direct native witness has the
printed trace bound and explicit TV ≤ Hellinger ≤ rate. The stronger raw
half ceiling remains available in `exists_uniform_source_sampler`. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.CurrentMatching.Constants SqrtDiffusion.Digestion
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding.SinglePath

theorem exists_source_sampler_source_bounds :
    ∃ S : PrintedCalibration 4,
      ∀ (d : ℕ) (hd : 1≤d) (ds ε δ eta : ℝ) (hds : 1≤ds) (hdsd : ds≤d)
        (hε : 0<ε) (hε1 : ε<1) (hδ : 0<δ) (hδ1 : δ≤1) (heta : 0<eta) (heta1 : eta≤1),
      let I : SamplerInputs:=⟨d,hd,ds,hds,hdsd,ε,hε,hε1,δ,hδ,hδ1,eta,heta,heta1⟩
      let p:=I.parameters S
      let A:=I.sampler S
      (let : MeasurableSpace A.Tape:=A.tapeMeasurable;
        DiffusionLower.Companion.ProgramMeasurability.FamilyMeasurable A.program 0) ∧
      (∀ (w : A.Tape) {y : EuclideanSpace ℝ (Fin d)} {tr : List (ScoreEvent (Fin d))},
        Replies (A.program w) y tr →
        (tr.length:ℝ)≤(Real.sqrt ds+eta*ds)*(p.ell d)^6 ∧
          ∀ e∈tr,δ≤e.1.variance) ∧
      (∀ (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior],
        (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ) →
        SqrtDiffusion.Channel.intrinsicDimension d δ prior.support≤ds →
        ∀ (esc : ℝ), 0≤esc →
        ∀ (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (hs : Measurable (Function.uncurry score)),
        HeatScoreRisk prior δ score esc →
        let : IsProbabilityMeasure (A.outputLaw score):=A.outputProbability score hs
        totalVariationDistance (A.outputLaw score) (gaussianVarianceTarget prior δ)≤
          Real.sqrt (squaredHellinger (A.outputLaw score) (gaussianVarianceTarget prior δ)) ∧
        Real.sqrt (squaredHellinger (A.outputLaw score) (gaussianVarianceTarget prior δ))≤
          ε+(p.ell d)^3*esc/Real.sqrt eta) := by
  obtain ⟨S⟩:=exists_printedCalibration (4:ℝ)
  refine ⟨S,?_⟩
  intro d hd ds ε δ eta hds hdsd hε hε1 hδ hδ1 heta heta1 I p A
  refine ⟨I.sampler_family S,?_,?_⟩
  · intro w y tr ht
    have H:=I.sampler_trace S w ht
    have hNonneg : 0≤(Real.sqrt ds+eta*ds)*(p.ell d)^6 := by positivity
    exact ⟨by nlinarith only [H.1,hNonneg],H.2⟩
  · intro prior hProb hMoment hIntrinsic esc hsc score hs hRisk
    let : IsProbabilityMeasure (A.outputLaw score):=A.outputProbability score hs
    exact ⟨totalVariationDistance_le_sqrt_squaredHellinger _ _,
      (I.sampler_accuracy S prior hMoment hIntrinsic score hs esc hsc hRisk).1⟩

end SqrtDiffusion.CurrentMatching.Final
