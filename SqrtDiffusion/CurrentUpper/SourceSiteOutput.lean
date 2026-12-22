import SqrtDiffusion.CurrentUpper.SourceSiteRealization

/-! The uncapped comparison returns the exact smoothed target. Operational
cap fallback is deliberately absent from this endpoint. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal

theorem sourceSite_terminal_output {d N J q NP n : ℕ}
    (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N) (hn : N≤n)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {D δ : ℝ} (hD : 0≤D)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0≤c.eta) (hδ : 0<δ) (hb : c.b= -Real.log δ/2)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hs : Measurable (Function.uncurry score)) (pad : Draw J (SourceGridData d NP)) :
    let dr:=sourceGridDraw c (N:=N) (J:=J) (q:=q) (NP:=NP) score
    let τ:=(probeLaw (ι:=Fin d) q).prod (sourceGridNoiseLaw d J NP)
    let T:=Measure.infinitePi (fun _ : ℕ => τ)
    ((analyticPanelBase prior hab.le).prod T).map (fun w => Real.sqrt δ •
      (stateAt n (siteIndexedRecorded dr pad (sourcePhysicalGrid c hab prior hD hmom heta w.1,w.2) n)).2)=
      gaussianVarianceTarget prior δ := by
  intro dr τ T
  let selector:=seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector (N:=N) (J:=J) score)
    (c.nativeSelector_measurable hab hN score hs)
  let predictor:=seededReadout (sourceGridNoiseLaw d J NP) (sourceGridRecorder c (N:=N) score)
    (measurable_sourceGridRecorder c score hs)
  let out : History N J (EuclideanSpace ℝ (Fin d)) (SourceGridData d NP) n → EuclideanSpace ℝ (Fin d):=
    fun h => Real.sqrt δ • (stateAt n h).2
  have hout : Measurable out:=(measurable_snd.comp (measurable_stateAt n)).const_smul (Real.sqrt δ)
  have hhist:=sourceGrid_site_physical_law (J:=J) (q:=q) (NP:=NP) c hab hN prior hD hmom heta score hs pad n
  have hterm : (analyticPanelGridLaw prior hD hmom heta hab.le N).map (fun x => x (terminal N))=
      Channel.outputLaw prior (-Real.log δ/2):=
    (analyticPanelGrid_terminal_marginal prior hD hmom heta hab.le hN).trans (congrArg (Channel.outputLaw prior) hb)
  have he:=exactLaw_terminal_gaussianVarianceTarget dr pad
    (analyticPanelGridLaw prior hD hmom heta hab.le N) T τ
    (analyticPanelGridKernel prior (a:=c.a) (b:=c.b) hD hmom heta N) selector predictor
    (measurable_sourceGridDraw c hab hN score hs) (freshCuts_infinitePi τ)
    (analyticPanelGrid_markov prior hD hmom heta hab.le hN)
    (analyticPanelGrid_diagonal prior hD hmom heta hab.le hN)
    (fun x _ => sourceGridDraw_row c hab hN score hs x) hn prior hδ hterm
  have hmap:=congrArg (fun ν : Measure (History N J (EuclideanSpace ℝ (Fin d)) (SourceGridData d NP) n) => ν.map out)
    hhist.map_eq
  have hcomp:=Measure.map_map (μ:=(analyticPanelBase prior hab.le).prod T) hout hhist.measurable
  exact hcomp.symm.trans (hmap.trans he)

end SqrtDiffusion.CurrentUpper
