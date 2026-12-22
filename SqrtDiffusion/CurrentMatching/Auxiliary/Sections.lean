import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Fixed-label sections of a jointly measurable three-argument function. -/
open MeasureTheory
namespace SqrtDiffusion.CurrentMatching.Auxiliary
variable {L A B C : Type*} [MeasurableSpace L] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace C]
theorem measurable_fixedLabel (f : L → A → B → C)
    (hf : Measurable (fun p : (L × A) × B => f p.1.1 p.1.2 p.2)) (l : L) :
    Measurable (fun p : A × B => f l p.1 p.2) :=
  hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
end SqrtDiffusion.CurrentMatching.Auxiliary
