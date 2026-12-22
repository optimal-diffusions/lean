import SqrtDiffusion.CurrentUpper.SourceFiniteDecisionLaw
import SqrtDiffusion.CurrentUpper.SourceNativeStateLaw

/-! The original raw right-cell sampler has exactly the selected finite-data
one-row kernel. The cache is shared and corrector noise is private. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceFiniteStateKernel (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) : Kernel (State N X) (State N X):=
  ((paddedRecording
    (seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector score) (c.nativeSelector_measurable hab hN score hs))
    (sourceFiniteRecording c score hs) (0 : Draw J (SourceGridData d (c.Jp*c.m)))) ⊗ₖ
    paddedCompletion (implementedLookup (sourceFiniteAddressKernel c hab hN hm hr score hs))).map Prod.snd

instance (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    IsMarkovKernel (sourceFiniteStateKernel (N:=N) (J:=J) (q:=q) c hab hN hm hr score hs):=
  Kernel.IsMarkovKernel.map _ measurable_snd

theorem sourceNativeStateKernel_eq_finite (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    sourceNativeStateKernel (N:=N) (J:=J) (q:=q) c hab hN hm hr score hs=
      sourceFiniteStateKernel (J:=J) (q:=q) c hab hN hm hr score hs := by
  apply Kernel.ext
  intro x
  let S:=seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector (N:=N) (J:=J) score)
    (c.nativeSelector_measurable hab hN score hs)
  let P:=sourceFiniteRecording (N:=N) (J:=J) (NP:=c.Jp*c.m) c score hs
  have hrow (x : State N X) (_ : x.1.val<N) :
      ((probeLaw (ι:=Fin d) q).prod (nativeNodalLaw d)).map (fun w => sourceProjectedDraw c score (x,w))=
        (S ⊗ₖ P) x:=sourceProjectedDraw_row c hab hN score hs x
  have H:=addressedSeedStep_law S P (0 : Draw J (SourceGridData d (c.Jp*c.m)))
    ((probeLaw (ι:=Fin d) q).prod (nativeNodalLaw d)) (sourceProjectedDraw c score)
    (measurable_sourceProjectedDraw c hab hN score hs) hrow
    (fun _ : Addr N J => SqrtDiffusion.Simulation.OneCoin.seedLaw d c.order)
    (sourceFiniteAddressReadout c hab hN hm hr score)
    (measurable_sourceFiniteAddressReadout c hab hN hm hr score hs) x
  have hseed (k : Addr N J) :
      seededReadout (SqrtDiffusion.Simulation.OneCoin.seedLaw d c.order)
        (sourceFiniteAddressReadout c hab hN hm hr score k)
        (measurable_sourceFiniteAddressReadout c hab hN hm hr score hs k)=
        sourceFiniteAddressKernel c hab hN hm hr score hs k:=rfl
  simp_rw [hseed] at H
  rw [sourceNativeStateKernel,seededReadout_apply]
  have he : (sourceProgramConfig c).rightAddressedStep (J:=J) (q:=q) hab hN hm hr score x=
      addressedSeedStep (sourceProjectedDraw c score) (sourceFiniteAddressReadout c hab hN hm hr score) x:=
    funext fun g => sourceNativeRow_projected c hab hN hm hr score x g
  change ((sourceProgramConfig c).nativeSeedLaw d N J q).map
    ((sourceProgramConfig c).rightAddressedStep hab hN hm hr score x)=_
  rw [he]
  exact H

end SqrtDiffusion.CurrentUpper
