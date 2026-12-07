import SqrtDiffusion.Diffusion.ReverseChannelEndpoint
import SqrtDiffusion.Diffusion.ReverseSolutionCut
import SqrtDiffusion.Diffusion.ReversePathKernel

/-! # All deterministic channel marginals of the constructed reverse path

The original clock and fixed eta are preserved by literal prefix restriction.
The existing returned-endpoint kernel transports q_a to q_b.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {D eta a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b)

/-- Each deterministic time evaluation of the same original full path has law q_t. -/
theorem reverseSolutionPath_eval_law (t : Icc a b) :
    ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)).map
      (fun p => reverseSolutionPath prior hD hm heta hab p t) =
      Channel.outputLaw prior t := by
  let basePast : E × VectorPath a b ι → E × VectorPath a t ι :=
    Prod.map id (vectorPast (a := a) t.2.2)
  have hp : Measurable basePast := measurable_id.prodMap (measurable_vectorPast t.2.2)
  have hlaw : ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)).map basePast =
      (Channel.outputLaw prior a).prod (vectorPathLaw t.2.1 ι) := by
    rw [show basePast=Prod.map id (forcingRestriction (a := a) le_rfl t.2.2) from rfl,
      ←Measure.map_prod_map _ _ measurable_id (measurable_forcingRestriction le_rfl t.2.2),
      Measure.map_id,vectorPathLaw_prefix t.2.2 t.2.1]
  calc
    _ = (((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)).map basePast).map
        (fun p => reverseSolutionPath prior hD hm heta t.2.1 p ⟨t,t.2.1,le_rfl⟩) := by
      rw [Measure.map_map (measurable_reverseSolutionPath_eval prior hD hm heta t.2.1 _) hp]
      congr 1
      funext p
      exact reverseSolutionPath_cut_value prior hD hm heta t.2.1 t.2.2 p.1 p.2
    _ = _ := by rw [hlaw,reverseSolutionPath_endpoint_law]

/-- Composition of the existing actual endpoint kernel is the original product endpoint law. -/
theorem reverseTransitionKernel_comp_eq_endpoint_map (mu : Measure E) [SFinite mu] :
    reverseTransitionKernel prior hD hm heta hab ∘ₘ mu =
    (mu.prod (vectorPathLaw hab ι)).map
      (fun p => reverseSolutionPath prior hD hm heta hab p ⟨b,hab,le_rfl⟩) := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.map_apply (measurable_reverseSolutionPath_eval prior hD hm heta hab _) hA,
    Measure.prod_apply ((measurable_reverseSolutionPath_eval prior hD hm heta hab _) hA)]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun w : VectorPath a b ι =>
      reverseSolutionPath prior hD hm heta hab (x,w) ⟨b,hab,le_rfl⟩) := by
    simpa only [Function.comp_def] using
      (measurable_reverseSolutionPath_eval prior hD hm heta hab ⟨b,hab,le_rfl⟩).comp
        measurable_prodMk_left
  rw [reverseTransitionKernel_apply,Measure.map_apply hx hA]
  rfl

/-- The constructed transition, rather than a kernel defined through a target law, transports q. -/
theorem reverseTransitionKernel_channel_transport :
    reverseTransitionKernel prior hD hm heta hab ∘ₘ Channel.outputLaw prior a =
      Channel.outputLaw prior b := by
  rw [reverseTransitionKernel_comp_eq_endpoint_map,reverseSolutionPath_endpoint_law]

end SqrtDiffusion.Diffusion
