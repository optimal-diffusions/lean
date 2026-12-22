import SqrtDiffusion.CurrentUpper.RetainedHistory

/-! The retained completion appends exactly the same decision and sampled
endpoint, with no extra randomness and no postselection. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

theorem retainedCompletion_apply (K : Kernel (X×U) X) [IsMarkovKernel K]
    (v : RetainedHistory X U × U) :
    retainedCompletion K v=(K (retainedCurrent v.1,v.2)).map (fun y => retainedPush (v,y)) := by
  unfold retainedCompletion
  rw [Kernel.map_apply _ measurable_retainedPush,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map measurable_retainedPush measurable_prodMk_left]
  rfl

theorem retainedDecisionStep_apply (D : Kernel X U) [IsMarkovKernel D]
    (K : Kernel (X×U) X) [IsMarkovKernel K] (f : UnitTest (RetainedHistory X U)) (h : RetainedHistory X U) :
    decisionStep (retainedDecision D) (retainedCompletion K) f h=
      ∫ u,∫ y,f (retainedPush ((h,u),y)) ∂K (retainedCurrent h,u) ∂D (retainedCurrent h) := by
  change (∫ u,∫ y,f y ∂retainedCompletion K (h,u) ∂D (retainedCurrent h))=_
  apply integral_congr_ae
  exact .of_forall fun u => by
    change (∫ y,f y ∂retainedCompletion K (h,u))=(∫ y,f (retainedPush ((h,u),y)) ∂K (retainedCurrent h,u))
    rw [retainedCompletion_apply]
    have hm : Measurable (fun y : X => retainedPush ((h,u),y)):=
      measurable_retainedPush.comp measurable_prodMk_left
    exact integral_map hm.aemeasurable f.measurable.aestronglyMeasurable

end SqrtDiffusion.CurrentUpper
