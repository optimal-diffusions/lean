import SqrtDiffusion.CurrentUpper.SourceExactFamily
import SqrtDiffusion.CurrentUpper.RetainedJointRow
import SqrtDiffusion.CurrentUpper.SourcePackedExactLaw

/-! The exact raw recording and augmented decision/completion are the same
joint row after dropping only the deterministic chosen-level metadata. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceRawExactJoint (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (E : Addr N J → Kernel X X) :
    Kernel (State N X) (Draw J (SourceAugmentedNoise d J q (c.Jp*c.m))×State N X):=
  let row:=sourceRawRecording (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
  paddedRecording row.fst row.condKernel 0 ⊗ₖ paddedCompletion (exactLookup E)

instance (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (E : Addr N J → Kernel X X) [∀ k,IsMarkovKernel (E k)] :
    IsMarkovKernel (sourceRawExactJoint (q:=q) c hab hN score hs E):=by
  unfold sourceRawExactJoint
  infer_instance

set_option maxHeartbeats 400000 in
theorem sourceRawExactJoint_map (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (E : Addr N J → Kernel X X) [∀ k,IsMarkovKernel (E k)] :
    (sourceRawExactJoint (q:=q) c hab hN score hs E).map (fun p => (p.1.2,p.2))=
      SourceAugmented.decision c ⊗ₖ SourceAugmented.completion c hab hN score hs (sourceExactFamily c E):=by
  classical
  let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
  let C:=paddedCompletion (exactLookup (Ω:=SourceAugmentedNoise d J q (c.Jp*c.m)) E)
  apply Kernel.ext
  intro x
  apply Measure.ext_of_lintegral
  intro f hf
  have hdrop : Measurable (fun p : Draw J (SourceAugmentedNoise d J q (c.Jp*c.m))×State N X => f (p.1.2,p.2)):=
    hf.comp (measurable_fst.snd.prodMk measurable_snd)
  rw [Kernel.lintegral_map _ (measurable_fst.snd.prodMk measurable_snd) _ hf]
  change (∫⁻ z,f (z.1.2,z.2) ∂(paddedRecording row.fst row.condKernel 0 ⊗ₖ C) x)=_
  rw [Kernel.lintegral_compProd _ _ _ hdrop,Kernel.lintegral_compProd _ _ _ hf]
  by_cases hx : x.1.val<N
  · have hD : SourceAugmented.decision (d:=d) (J:=J) (q:=q) c x=sourceAugmentedNoiseLaw d J q (c.Jp*c.m):=by
      unfold SourceAugmented.decision
      rw [Kernel.piecewise_apply,ite_eq_left (show x∈SourceAugmented.live from hx)]
      rfl
    have hL : paddedRecording row.fst row.condKernel 0 x=
        (sourceAugmentedNoiseLaw d J q (c.Jp*c.m)).map (fun w => sourceRawDraw c score (x,w)):=by
      rw [paddedRecording_active _ _ _ _ hx]
      exact (sourceRawDraw_row c hab hN score hs x).symm
    have hm : Measurable (fun w : SourceAugmentedNoise d J q (c.Jp*c.m) => sourceRawDraw c score (x,w)):=
      (measurable_sourceRawDraw c hab hN score hs).comp measurable_prodMk_left
    have hIF : Measurable (fun v : (State N X×Draw J (SourceAugmentedNoise d J q (c.Jp*c.m)))×State N X =>
        f (v.1.2.2,v.2)):=hf.comp (measurable_fst.snd.snd.prodMk measurable_snd)
    have hIraw:=hIF.lintegral_kernel_prod_right' (κ:=C)
    have hI : Measurable (fun a : Draw J (SourceAugmentedNoise d J q (c.Jp*c.m)) => ∫⁻ y,f (a.2,y) ∂C (x,a)):=
      hIraw.comp measurable_prodMk_left
    rw [hD,hL,lintegral_map hI hm]
    apply lintegral_congr
    intro w
    rw [sourceExact_augmentedCompletion]
    rfl
  · have hD : SourceAugmented.decision (d:=d) (J:=J) (q:=q) c x=Measure.dirac 0:=by
      unfold SourceAugmented.decision
      rw [Kernel.piecewise_apply,ite_eq_right (show x∉SourceAugmented.live from hx)]
      rfl
    have hIL : Measurable (fun a : Draw J (SourceAugmentedNoise d J q (c.Jp*c.m)) => ∫⁻ y,f (a.2,y) ∂C (x,a)):=
      hdrop.lintegral_kernel_prod_right' (κ:=C.sectR x)
    have hIR : Measurable (fun a : SourceAugmentedNoise d J q (c.Jp*c.m) =>
        ∫⁻ y,f (a,y) ∂SourceAugmented.completion c hab hN score hs (sourceExactFamily c E) (x,a)):=
      hf.lintegral_kernel_prod_right' (κ:=(SourceAugmented.completion c hab hN score hs (sourceExactFamily c E)).sectR x)
    rw [hD,paddedRecording_inactive _ _ _ _ hx]
    change (∫⁻ a,∫⁻ y,f (a.2,y) ∂C (x,a) ∂Measure.dirac 0)=
      ∫⁻ a,∫⁻ y,f (a,y) ∂SourceAugmented.completion c hab hN score hs (sourceExactFamily c E) (x,a) ∂Measure.dirac 0
    rw [lintegral_dirac' _ hIL,lintegral_dirac' _ hIR]
    rw [SourceAugmented.completion_terminal _ _ _ _ _ _ _ hx]
    change (∫⁻ y,f (0,y) ∂C (x,0))=∫⁻ y,f (0,y) ∂Measure.dirac x
    rw [show C (x,0)=Measure.dirac x from paddedCompletion_inactive _ _ hx]

end SqrtDiffusion.CurrentUpper
