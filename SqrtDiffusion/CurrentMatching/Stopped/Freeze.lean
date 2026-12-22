import SqrtDiffusion.Diffusion.CanonicalSpatialExit
import SqrtDiffusion.Diffusion.CanonicalStoppedContinuation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! A common literal freezing map on canonical continuous paths.
Infinity means no exit and is clipped to the final endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

def clippedTime (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (omega : H × VectorPath a b ι) : Icc a b := (tau omega).untopD ⟨b,hab,le_rfl⟩

def freeze (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (omega : H × VectorPath a b ι) : H × VectorPath a b ι :=
  (omega.1, ⟨fun t => omega.2 (min t (clippedTime hab tau omega)),
    omega.2.continuous.comp (continuous_id.min continuous_const)⟩)

theorem measurable_freeze (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) : Measurable (freeze hab tau) := by
  apply measurable_fst.prodMk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact continuous_eval.measurable.comp
    (measurable_snd.prodMk (measurable_const.min (htau.measurable'.untopD ⟨b,hab,le_rfl⟩)))

omit [MeasurableSpace H] in
theorem freeze_before (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (omega : H × VectorPath a b ι) (t : Icc a b)
    (ht : (t : WithTop (Icc a b))≤tau omega) : (freeze hab tau omega).2 t=omega.2 t := by
  change omega.2 (min t (clippedTime hab tau omega))=omega.2 t
  apply congrArg omega.2
  apply min_eq_left
  unfold clippedTime
  cases hτ : tau omega with
  | top => rw [WithTop.untopD_top]; exact t.property.2
  | coe r => simpa only [hτ,WithTop.untopD_coe,WithTop.coe_le_coe] using ht

omit [MeasurableSpace H] in
theorem freeze_prefix (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (omega : H × VectorPath a b ι) (t : Icc a b)
    (ht : (t : WithTop (Icc a b))≤tau omega) :
    prefixObservation t omega=prefixObservation t (freeze hab tau omega) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply ContinuousMap.ext
    intro r
    exact (freeze_before hab tau omega ⟨r.val,r.property.1,r.property.2.trans t.property.2⟩
    ((WithTop.coe_le_coe.mpr (show (⟨r.val,r.property.1,r.property.2.trans t.property.2⟩ : Icc a b)≤t from r.property.2)).trans ht)).symm

theorem freeze_stopping (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) (omega : H × VectorPath a b ι) :
    tau (freeze hab tau omega)=tau omega :=
  (canonicalStoppingTime_eq_of_prefix hab tau htau omega _ (freeze_prefix hab tau omega)).symm

omit [MeasurableSpace H] in
theorem freeze_no_exit (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    {omega : H × VectorPath a b ι} (h : tau omega=⊤) : freeze hab tau omega=omega := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply ContinuousMap.ext
    intro t
    exact freeze_before hab tau omega t (by rw [h]; exact le_top)

theorem freeze_idempotent (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) (omega : H × VectorPath a b ι) :
    freeze hab tau (freeze hab tau omega)=freeze hab tau omega := by
  have hTime : clippedTime hab tau (freeze hab tau omega)=clippedTime hab tau omega :=
    congrArg (fun t => t.untopD ⟨b,hab,le_rfl⟩) (freeze_stopping hab tau htau omega)
  refine Prod.ext ?_ ?_
  · rfl
  · apply ContinuousMap.ext
    intro t
    change omega.2 (min (min t (clippedTime hab tau (freeze hab tau omega))) (clippedTime hab tau omega))=
    omega.2 (min t (clippedTime hab tau omega))
    rw [hTime,min_assoc,min_self]

end SqrtDiffusion.CurrentMatching.Stopped
