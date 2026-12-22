import SqrtDiffusion.CurrentUpper.SourceNativeSampler

/-! Exact state-kernel iteration of the raw right-cell config256 sampler.
This identity does not pass through an alternative left-cell program. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceNativeStateKernel (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) : Kernel (State N X) (State N X):=
  seededReadout ((sourceProgramConfig c).nativeSeedLaw d N J q)
    (Function.uncurry ((sourceProgramConfig c).rightAddressedStep hab hN hm hr score))
    ((sourceProgramConfig c).rightAddressedStep_measurable hab hN hm hr score hs)

instance (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    IsMarkovKernel (sourceNativeStateKernel (N:=N) (J:=J) (q:=q) c hab hN hm hr score hs):=by
  unfold sourceNativeStateKernel
  infer_instance

theorem sourceNativeSampler_exact_outputLaw (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    (sourceNativeSampler c d N J q hab hN hm hr).outputLaw score=
      (((stdGaussian X).map (startTag (N:=N))).bind
        (sourceNativeStateKernel (J:=J) (q:=q) c hab hN hm hr score hs ^ c.cap N J)).map c.nativeReadout := by
  let c':=sourceProgramConfig c
  let T:=c'.rightAddressedStep (J:=J) (q:=q) hab hN hm hr score
  have hT:=c'.rightAddressedStep_measurable (J:=J) (q:=q) hab hN hm hr score hs
  let F:=fun p : State N X × (Fin (c.cap N J) → AddressedRowSeed c' d N J q) =>
    Simulation.FiniteSeedIteration.run T (c.cap N J) p.1 p.2
  have hF : Measurable F:=Simulation.FiniteSeedIteration.measurable_run T hT _
  have htag : Measurable (startTag (N:=N) : X → State N X):=
    (measurable_const (a:=(0:Site N))).prodMk measurable_id
  have hpair:=Measure.map_prod_map (stdGaussian X)
    (Measure.pi (fun _ : Fin (c.cap N J) => c'.nativeSeedLaw d N J q)) htag measurable_id
  rw [Measure.map_id] at hpair
  have hApply (v : State N X) : sourceNativeStateKernel (J:=J) (q:=q) c hab hN hm hr score hs v=
      (c'.nativeSeedLaw d N J q).map (T v):=seededReadout_apply _ _ _ v
  have hIter:=Simulation.FiniteSeedIteration.prod_map_run_eq_bind_pow T hT
    (c'.nativeSeedLaw d N J q) (sourceNativeStateKernel (J:=J) (q:=q) c hab hN hm hr score hs) hApply
    (c.cap N J) ((stdGaussian X).map (startTag (N:=N)))
  rw [←hIter,hpair,Measure.map_map hF (htag.prodMap measurable_id),
    Measure.map_map c.nativeReadout_measurable (hF.comp (htag.prodMap measurable_id))]
  apply Measure.map_congr
  exact .of_forall fun w => sourceNativeSampler_run c hab hN hm hr score w

end SqrtDiffusion.CurrentUpper
