import Mathlib.Probability.Kernel.Composition.Prod

/-! # Explicit measurable bind/map identities for the fresh execution law -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem dispatch_bind_map (μ : Measure X) (f : X → Y) (hf : Measurable f)
    (κ : Y → Measure Z) (hκ : Measurable κ) :
    (μ.map f).bind κ = μ.bind (fun x => κ (f x)) := by
  unfold Measure.bind
  rw [Measure.map_map hκ hf]
  rfl

theorem dispatch_map_bind (μ : Measure X) (κ : X → Measure Y) (hκ : Measurable κ)
    (f : Y → Z) (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun x => (κ x).map f) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hf, Measure.map_map (Measure.measurable_map f hf) hκ]
  rfl

theorem dispatch_prod_map (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (f : X × Y → Z) (hf : Measurable f) :
    (μ.prod ν).map f = μ.bind (fun x => ν.map (fun y => f (x,y))) := by
  rw [Measure.prod, dispatch_map_bind _ _ Measurable.map_prodMk_left _ hf]
  congr 1
  funext x
  rw [Measure.map_map hf measurable_prodMk_left]
  rfl

end SqrtDiffusion.Algorithm.Execution
