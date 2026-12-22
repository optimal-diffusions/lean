import SqrtDiffusion.CurrentMatching.Stopped.Prefix

/-! Globally measurable versions of the frozen history on a deterministic
past. On each exit cell these versions equal the actual frozen path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

def holdAt (hab : a≤b) (r : Icc a b) (omega : H × VectorPath a b ι) : H × VectorPath a b ι :=
  freeze hab (fun _ => (r : WithTop (Icc a b))) omega

theorem measurable_holdAt_past (hab : a≤b) (r : Icc a b) :
    Measurable[brownianHistoryFiltration hab r] (holdAt (H:=H) (ι:=ι) hab r) := by
  let : MeasurableSpace (H × VectorPath a b ι):=brownianHistoryFiltration hab r
  apply (measurable_prefixObservation_at hab r).fst.prodMk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_brownianValue_at hab (show min t r≤r from min_le_right _ _)

theorem freeze_holdAt_eq (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) (r : Icc a b)
    (omega : H × VectorPath a b ι) (hExit : tau omega≤(r : WithTop (Icc a b))) :
    freeze hab tau (holdAt hab r omega)=freeze hab tau omega := by
  apply (freeze_congr_of_prefix hab tau htau omega (holdAt hab r omega) ?_).symm
  intro t ht
  exact freeze_prefix hab (fun _ => (r : WithTop (Icc a b))) omega t (ht.trans hExit)

def frozenPast (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (r : Icc a b) : H × VectorPath a b ι → H × VectorPath a b ι := freeze hab tau ∘ holdAt hab r

theorem measurable_frozenPast (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) (r : Icc a b) :
    Measurable[brownianHistoryFiltration hab r] (frozenPast hab tau r) :=
  (measurable_freeze hab tau htau).comp (measurable_holdAt_past hab r)

theorem frozenPast_eq (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) (r : Icc a b)
    (omega : H × VectorPath a b ι) (hExit : tau omega≤(r : WithTop (Icc a b))) :
    frozenPast hab tau r omega=freeze hab tau omega := freeze_holdAt_eq hab tau htau r omega hExit

end SqrtDiffusion.CurrentMatching.Stopped
