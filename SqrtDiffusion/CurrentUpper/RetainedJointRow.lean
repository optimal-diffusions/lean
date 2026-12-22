import SqrtDiffusion.CurrentUpper.SourcePackedStep

/-! A retained-history step depends only on the joint law of the raw
record and endpoint, even when redundant decision metadata are present. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

theorem retainedDecisionKernel_apply (D : Kernel X U) [IsMarkovKernel D]
    (A : Kernel (X×U) X) [IsMarkovKernel A] (h : RetainedHistory X U) :
    decisionKernel (retainedDecision D) (retainedCompletion A) h=
      ((D ⊗ₖ A) (retainedCurrent h)).map (fun p => retainedPush ((h,p.1),p.2)):=by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun p : U×X => retainedPush ((h,p.1),p.2)):=
    measurable_retainedPush.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hfp : Measurable (fun p : U×X => f (retainedPush ((h,p.1),p.2))):=hf.comp hm
  have hfs : Measurable (fun p : U×RetainedHistory X U => f p.2):=hf.comp measurable_snd
  rw [decisionKernel,Kernel.map_apply _ measurable_snd,lintegral_map hf measurable_snd,
    Kernel.lintegral_compProd _ _ _ hfs,lintegral_map hf hm,
    Kernel.lintegral_compProd _ _ _ hfp]
  change (∫⁻ u,∫⁻ y,f y ∂retainedCompletion A (h,u) ∂D (retainedCurrent h))=_
  apply lintegral_congr
  intro u
  have hu : Measurable (fun y : X => retainedPush ((h,u),y)):=
    measurable_retainedPush.comp measurable_prodMk_left
  rw [retainedCompletion_apply,lintegral_map hf hu]

universe u
variable {N J : ℕ} {Z V : Type u} [MeasurableSpace Z] [MeasurableSpace V]

theorem sourcePackedStep_eq_retained (K : Kernel (State N Z) (Draw J V×State N Z)) [IsMarkovKernel K]
    (D : Kernel (State N Z) V) [IsMarkovKernel D]
    (A : Kernel (State N Z×V) (State N Z)) [IsMarkovKernel A]
    (hK : K.map (fun p => (p.1.2,p.2))=D ⊗ₖ A) :
    sourcePackedStep K=decisionKernel (retainedDecision D) (retainedCompletion A):=by
  apply Kernel.ext
  intro h
  rw [sourcePackedStep_apply,retainedDecisionKernel_apply,←hK,Kernel.map_apply _ (measurable_fst.snd.prodMk measurable_snd)]
  have hm : Measurable (fun p : V×State N Z => retainedPush ((h,p.1),p.2)):=
    measurable_retainedPush.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [Measure.map_map hm (measurable_fst.snd.prodMk measurable_snd)]
  rfl

end SqrtDiffusion.CurrentUpper
