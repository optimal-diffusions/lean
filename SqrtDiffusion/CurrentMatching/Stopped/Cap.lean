import SqrtDiffusion.CurrentMatching.Stopped.Freeze

/-! No exit is represented by stopping at the final endpoint. Clipping
the stopping time preserves the entire actual frozen path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

omit [MeasurableSpace H] in
theorem clippedTime_coe (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (omega : H × VectorPath a b ι) :
    (clippedTime hab tau omega : WithTop (Icc a b))=min (tau omega) (⟨b,hab,le_rfl⟩ : Icc a b) := by
  unfold clippedTime
  cases hτ : tau omega with
  | top => rw [WithTop.untopD_top,min_eq_right le_top]
  | coe r =>
    simp only [WithTop.untopD_coe]
    exact (min_eq_left (WithTop.coe_le_coe.mpr (show r≤(⟨b,hab,le_rfl⟩ : Icc a b) from r.property.2))).symm

theorem isStoppingTime_clippedTime (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) :
    IsStoppingTime (brownianHistoryFiltration hab)
      (fun omega => (clippedTime hab tau omega : WithTop (Icc a b))) := by
  convert htau.min_const (⟨b,hab,le_rfl⟩ : Icc a b) using 1
  exact funext (clippedTime_coe hab tau)

omit [MeasurableSpace H] in
theorem freeze_clippedTime (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b)) :
    freeze hab (fun omega => (clippedTime hab tau omega : WithTop (Icc a b)))=freeze hab tau := by
  funext omega
  rfl

end SqrtDiffusion.CurrentMatching.Stopped
