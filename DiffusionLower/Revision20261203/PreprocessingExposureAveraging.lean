import DiffusionLower.Revision20261203.PreprocessingActualExposure
import DiffusionLower.Revision20261203.PreprocessingLabeledFreshHistory

/-! Integrate true statistics after independently replacing just the
unobserved books. The stability condition includes the exposure set
itself, so the tests chosen from that history are preserved as well. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1900000

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]

theorem lintegral_adaptive_unexposed_replacement (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (exposed : (I → X) → Finset I)
    (hMeas : ∀ J, MeasurableSet {x | exposed x=J})
    (hStable : ∀ x y : I → X, (∀ i ∈ exposed x, y i=x i) → exposed y=exposed x)
    (F : (I → X) → ℝ≥0∞) (hF : Measurable F) :
    let P := Measure.pi ν
    (∫⁻ x, F x ∂P)=∫⁻ z : (I → X) × (I → X), F (keepExposed (exposed z.1) z.1 z.2) ∂P.prod P := by
  intro P
  let K := fun z : (I → X) × (I → X) => swapUnexposed (exposed z.1) z
  have hK : MeasurePreserving K (P.prod P) (P.prod P) :=
    adaptive_unexposed_swap_preserves_product ν exposed hMeas hStable
  have hfst : MeasurePreserving (Prod.fst : (I → X) × (I → X) → I → X) (P.prod P) P :=
    measurePreserving_fst
  have h := hfst.comp hK
  let g : (I → X) × (I → X) → (I → X) := Prod.fst ∘ K
  have hg : MeasurePreserving g (P.prod P) P := h
  change _ = ∫⁻ z, F (g z) ∂P.prod P
  rw [← lintegral_map hF hg.measurable,hg.map_eq]

theorem measurable_keep_dynamic (exposed : (I → X) → Finset I)
    (hMeas : ∀ J, MeasurableSet {x | exposed x=J}) :
    Measurable (fun z : (I → X) × (I → X) => keepExposed (exposed z.1) z.1 z.2) := by
  classical
  apply Measurable.of_eval
  intro i
  have hE : MeasurableSet {p : (I → X) × (I → X) | i∈exposed p.1} := by
    have H : {p : (I → X) × (I → X) | i∈exposed p.1}
        = ⋃ J : Finset I, ⋃ (_ : i∈J), {p | exposed p.1=J} := by
      ext p
      simp
    rw [H]
    exact MeasurableSet.iUnion (fun J => MeasurableSet.iUnion (fun _ => (hMeas J).preimage measurable_fst))
  exact ((measurable_pi_apply i).comp measurable_fst).ite hE
    ((measurable_pi_apply i).comp measurable_snd)

theorem measure_adaptive_unexposed_replacement (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (exposed : (I → X) → Finset I)
    (hMeas : ∀ J, MeasurableSet {x | exposed x=J})
    (hStable : ∀ x y : I → X, (∀ i ∈ exposed x, y i=x i) → exposed y=exposed x)
    (E : Set (I → X)) (hE : MeasurableSet E) :
    let P := Measure.pi ν
    P E = (P.prod P) {z | keepExposed (exposed z.1) z.1 z.2∈E} := by
  intro P
  let K := fun z : (I → X) × (I → X) => swapUnexposed (exposed z.1) z
  have hK : MeasurePreserving K (P.prod P) (P.prod P) :=
    adaptive_unexposed_swap_preserves_product ν exposed hMeas hStable
  have hfst : MeasurePreserving (Prod.fst : (I → X) × (I → X) → I → X) (P.prod P) P :=
    measurePreserving_fst
  have h := hfst.comp hK
  let g : (I → X) × (I → X) → (I → X) := Prod.fst ∘ K
  have hg : MeasurePreserving g (P.prod P) P := h
  change P E=(P.prod P) (g ⁻¹' E)
  rw [← Measure.map_apply hg.measurable hE,hg.map_eq]

end
end DiffusionLower.Revision20261203
