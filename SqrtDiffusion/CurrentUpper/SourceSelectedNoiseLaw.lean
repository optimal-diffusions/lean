import SqrtDiffusion.CurrentUpper.SourceGridDraw
import SqrtDiffusion.Algorithm.Execution.DispatchMeasureComposition

/-! A selector depending on its bank may choose a candidate predictor array.
The selected array is still fresh with its original finite Gaussian law;
no conditioning on regularity or accuracy is used. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.NovemberGridPadding
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem sharedFreshProjection_law (mu : Measure A) (nu : Measure B) (rho : Measure C)
    [SFinite nu] [SFinite rho] (f : A×B → C) (hf : Measurable f)
    (hrow : ∀ a,nu.map (fun b => f (a,b))=rho) :
    (mu.prod nu).map (fun p => (p.1,f p))=mu.prod rho := by
  rw [dispatch_prod_map _ _ _ (measurable_fst.prodMk hf)]
  have he (a : A) : nu.map (fun b => (a,f (a,b)))=rho.map (Prod.mk a):=by
    rw [←hrow a]
    exact (Measure.map_map (μ:=nu) (f:=fun b => f (a,b)) (g:=Prod.mk a)
      measurable_prodMk_left (hf.comp measurable_prodMk_left)).symm
  simp_rw [he]
  simpa only [id_eq,Measure.map_id] using (dispatch_prod_map mu rho id measurable_id).symm

theorem sourceSelectedNoise_law (d J NP : ℕ) {A : Type*} [MeasurableSpace A]
    (mu : Measure A) (choose : A → Level J) (hchoose : Measurable choose) :
    (mu.prod (sourceGridNoiseLaw d J NP)).map (fun p => (p.1,p.2 (choose p.1)))=
      mu.prod (Measure.pi (fun _ : Fin NP => stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have heval : Measurable (fun p : Level J × SourceGridNoise d J NP => p.2 p.1):=
    measurable_from_prod_countable_right fun _ => measurable_pi_apply _
  exact sharedFreshProjection_law mu _ _ (fun p : A×SourceGridNoise d J NP => p.2 (choose p.1))
    (heval.comp ((hchoose.comp measurable_fst).prodMk measurable_snd))
    (fun a => sourceGridNoiseLaw_eval d J NP (choose a))

end SqrtDiffusion.CurrentUpper
