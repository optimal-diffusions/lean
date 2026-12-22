import SqrtDiffusion.CurrentUpper.SourceRetainRecorded
import SqrtDiffusion.CurrentUpper.RetainedTransition

/-! A packed history appends the actual raw decision and endpoint of a
joint source row. The selected level is redundant metadata. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z U : Type u} [MeasurableSpace Z] [MeasurableSpace U]
local notation "H" => RetainedHistory (State N Z) U

def sourcePackedAdvance (v : H × (Draw J U × State N Z)) : H:=
  retainedPush ((v.1,v.2.1.2),v.2.2)

theorem measurable_sourcePackedAdvance : Measurable (sourcePackedAdvance (N:=N) (J:=J) (Z:=Z) (U:=U)):=
  measurable_retainedPush.comp ((measurable_fst.prodMk measurable_snd.fst.snd).prodMk measurable_snd.snd)

def sourcePackedStep (K : Kernel (State N Z) (Draw J U × State N Z)) : Kernel H H:=
  ((Kernel.id : Kernel H H) ×ₖ K.comap retainedCurrent measurable_retainedCurrent).map sourcePackedAdvance

instance (K : Kernel (State N Z) (Draw J U × State N Z)) [IsMarkovKernel K] : IsMarkovKernel (sourcePackedStep K):=
  Kernel.IsMarkovKernel.map _ measurable_sourcePackedAdvance

instance sourcePackedStep_pow (K : Kernel (State N Z) (Draw J U × State N Z)) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (sourcePackedStep K ^ n):=by
  induction n with
  | zero => change IsMarkovKernel Kernel.id; infer_instance
  | succ n ih =>
    rw [pow_succ]
    change IsMarkovKernel ((sourcePackedStep K ^ n) ∘ₖ sourcePackedStep K)
    infer_instance

theorem sourcePackedStep_apply (K : Kernel (State N Z) (Draw J U × State N Z)) [IsMarkovKernel K] (h : H) :
    sourcePackedStep K h=(K (retainedCurrent h)).map (fun p => retainedPush ((h,p.1.2),p.2)):=by
  unfold sourcePackedStep
  rw [Kernel.map_apply _ measurable_sourcePackedAdvance,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map measurable_sourcePackedAdvance measurable_prodMk_left]
  rfl

set_option maxHeartbeats 400000 in
theorem sourceRetainRecorded_next_map (pad : U×State N Z) (n : ℕ)
    (mu : Measure (History N J Z U n)) [IsProbabilityMeasure mu]
    (K : Kernel (State N Z) (Draw J U × State N Z)) [IsMarkovKernel K] :
    ((mu ⊗ₘ K.comap (stateAt n) (measurable_stateAt n)).map (recordedAppend n)).map
      (sourceRetainRecorded pad (n+1))=
      (mu.map (sourceRetainRecorded pad n)).bind (sourcePackedStep K):=by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm:=measurable_sourceRetainRecorded (J:=J) pad n
  have hm':=measurable_sourceRetainRecorded (J:=J) pad (n+1)
  have hI : Measurable (fun h : H => ∫⁻ y,f y ∂sourcePackedStep K h):=hf.lintegral_kernel
  have hmpack : Measurable (fun h : History N J Z U (n+1) => f (sourceRetainRecorded pad (n+1) h)):=hf.comp hm'
  have hmapp : Measurable (fun v : History N J Z U n × (Draw J U × State N Z) =>
      f (sourceRetainRecorded pad (n+1) (recordedAppend n v))):=hmpack.comp (recordedAppend n).measurable
  rw [lintegral_map hf hm',lintegral_map hmpack (recordedAppend n).measurable,
    Measure.lintegral_compProd hmapp,
    Measure.lintegral_bind (sourcePackedStep K).measurable.aemeasurable hf.aemeasurable,lintegral_map hI hm]
  apply lintegral_congr
  intro h
  have hmrow : Measurable (fun p : Draw J U×State N Z =>
      retainedPush ((sourceRetainRecorded pad n h,p.1.2),p.2)):=
    measurable_sourcePackedAdvance.comp measurable_prodMk_left
  rw [sourcePackedStep_apply,lintegral_map hf hmrow]
  simp only [Kernel.comap_apply,sourceRetainRecorded_current]
  exact lintegral_congr fun p => congrArg f (sourceRetainRecorded_append pad n h p.1 p.2)

end SqrtDiffusion.CurrentUpper
