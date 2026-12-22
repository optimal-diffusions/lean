import SqrtDiffusion.CurrentUpper.RetainedHistoryLaw
import SqrtDiffusion.Algorithm.Execution.DispatchMeasureComposition

/-! Full retained-history laws preserve every measurably read state law,
including a timeout readout, under any original starting distribution. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution
variable {X U V : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]

theorem retainedHistoryMeasure_readout (mu : Measure X) (D : Kernel X U) [IsMarkovKernel D]
    (K : Kernel (X×U) X) [IsMarkovKernel K] (pad : U×X) (n : ℕ)
    (readout : X → V) (hr : Measurable readout) :
    (((mu.map (retainedStart pad)).bind
      (decisionKernel (retainedDecision D) (retainedCompletion K)^n)).map (readout ∘ retainedCurrent))=
      (mu.bind (decisionKernel D K^n)).map readout := by
  let H:=decisionKernel (retainedDecision D) (retainedCompletion K)^n
  let T:=decisionKernel D K^n
  have hm : Measurable (fun x : X => H (retainedStart pad x)):=H.measurable.comp (measurable_retainedStart pad)
  have he : (fun x : X => (H (retainedStart pad x)).map (readout ∘ retainedCurrent))=
      (fun x : X => (T x).map readout):=by
    funext x
    rw [←Measure.map_map hr measurable_retainedCurrent,retainedDecisionKernel_pow_current D K n (retainedStart pad x)]
    rfl
  rw [dispatch_bind_map mu (retainedStart pad) (measurable_retainedStart pad) H H.measurable,
    dispatch_map_bind mu _ hm _ (hr.comp measurable_retainedCurrent),
    dispatch_map_bind mu T T.measurable readout hr,he]

end SqrtDiffusion.CurrentUpper
