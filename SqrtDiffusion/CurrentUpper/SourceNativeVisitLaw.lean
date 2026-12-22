import SqrtDiffusion.CurrentUpper.SourceNativeProjection
import SqrtDiffusion.CurrentUpper.SourceFiniteCorrector
import SqrtDiffusion.Algorithm.Execution.DispatchMeasureComposition

/-! Integrating the identical raw native tree over its original infinite
node tape and private corrector seed gives the finite retained-data kernel. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d r n NP : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceNativeVisit_law (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a eta R H : ℝ) (hH : 0≤H) (hw : ∀ j,Continuous (w.weight j)) (z cache : X)
    (hsize : cells≤m.startup+NP) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    ((nativeNodalLaw d).prod (seedLaw d n)).map (fun p =>
      (run score (visitAfterCacheRight m w cells s a z cache p.1 eta R H hH p.2)).1)=
      (Measure.pi (fun _ : Fin NP => stdGaussian X)).bind (fun noise =>
        sourceFiniteCorrectorKernel m w cells s a eta R H hH hw n score hs (z,cache,noise)) := by
  let x : ReadyVisit d r (SourceFiniteLabels d NP):=sourceFiniteReady m w cells s a hw
  let F : (Fin NP → X)×Seed d n → X:=fun p => x.rightReadout n score eta R H hH ((z,cache,p.1),p.2)
  have hpair : Measurable (fun p : (Fin NP → X)×Seed d n => ((z,cache,p.1),p.2)):=
    (measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  have hF : Measurable F:=(x.rightReadout_measurable n score hs eta R H hH).comp hpair
  let projection : (ℕ → X)×Seed d n → (Fin NP → X)×Seed d n:=
    fun p => (sourceNativeNoiseProjection m.startup NP p.1,p.2)
  have hp : MeasurePreserving (sourceNativeNoiseProjection (d:=d) m.startup NP)
      (nativeNodalLaw d) (Measure.pi (fun _ : Fin NP => stdGaussian X)):=
    ⟨measurable_sourceNativeNoiseProjection _ _,sourceNativeNoiseProjection_law _ _⟩
  have hproj : MeasurePreserving projection ((nativeNodalLaw d).prod (seedLaw d n))
      ((Measure.pi (fun _ : Fin NP => stdGaussian X)).prod (seedLaw d n)):=hp.prod (MeasurePreserving.id _)
  have he : (fun p : (ℕ → X)×Seed d n =>
      (run score (visitAfterCacheRight m w cells s a z cache p.1 eta R H hH p.2)).1)=F ∘ projection:=by
    funext p
    exact congrArg (fun program => (run score program).1)
      (sourceNativeProjection_visit m w z cache s a eta R H hH p.1 cells hsize p.2)
  rw [he,←Measure.map_map hF hproj.measurable,hproj.map_eq,dispatch_prod_map _ _ F hF]
  congr 1
  funext noise
  rw [sourceFiniteCorrectorKernel,seededReadout_apply]

end SqrtDiffusion.CurrentUpper
