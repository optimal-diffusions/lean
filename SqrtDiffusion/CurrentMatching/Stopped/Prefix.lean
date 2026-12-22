import SqrtDiffusion.CurrentMatching.Stopped.Freeze

/-! Deterministic prefix locality of freezing and of the literal stopped
coefficient. These statements require no probability law or null event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3General
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

omit [MeasurableSpace H] in
theorem le_clippedTime_iff (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (omega : H × VectorPath a b ι) (t : Icc a b) :
    t≤clippedTime hab tau omega ↔ (t : WithTop (Icc a b))≤tau omega := by
  unfold clippedTime
  cases hτ : tau omega with
  | top => simp only [WithTop.untopD_top,le_top,iff_true]; exact t.property.2
  | coe r => simp only [WithTop.untopD_coe,WithTop.coe_le_coe]

theorem freeze_congr_of_prefix (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) (omega omega' : H × VectorPath a b ι)
    (hp : ∀ t : Icc a b,(t : WithTop (Icc a b))≤tau omega →
      prefixObservation t omega=prefixObservation t omega') : freeze hab tau omega=freeze hab tau omega' := by
  have hτ:=canonicalStoppingTime_eq_of_prefix hab tau htau omega omega' hp
  have hc : clippedTime hab tau omega=clippedTime hab tau omega' := congrArg (fun t => t.untopD ⟨b,hab,le_rfl⟩) hτ
  have hclip : ((clippedTime hab tau omega : Icc a b) : WithTop (Icc a b))≤tau omega :=
    (le_clippedTime_iff hab tau omega _).1 le_rfl
  refine Prod.ext ?_ ?_
  · change omega.1=omega'.1
    exact congrArg (fun p : H × VectorPath a (clippedTime hab tau omega).val ι => p.1) (hp _ hclip)
  · apply ContinuousMap.ext
    intro t
    let r:=min t (clippedTime hab tau omega)
    have hr : (r : WithTop (Icc a b))≤tau omega := (le_clippedTime_iff hab tau omega r).1 (min_le_right _ _)
    have H:=congrArg (fun p : H × VectorPath a r.val ι => p.2 ⟨r.val,r.property.1,le_rfl⟩) (hp r hr)
    change omega.2 (min t (clippedTime hab tau omega))=omega'.2 (min t (clippedTime hab tau omega'))
    rw [← hc]
    exact H

theorem stoppedCoefficient_freeze (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau)
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (t : Icc a b) (omega : H × VectorPath a b ι) :
    stopCoeff tau Theta t (freeze hab tau omega)=stopCoeff tau Theta t omega := by
  classical
  unfold stopCoeff
  rw [freeze_stopping hab tau htau omega]
  split_ifs with ht
  · rfl
  · exact (canonicalProgressive_eq_of_prefix hab Theta hTheta t omega _
      (freeze_prefix hab tau omega t (le_of_lt (lt_of_not_ge ht)))).symm

end SqrtDiffusion.CurrentMatching.Stopped
