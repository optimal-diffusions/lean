import SqrtDiffusion.CurrentMatching.Stopped.FutureLaw
import SqrtDiffusion.CurrentMatching.Stopped.Reconstruction

/-! Future increments as full continuous paths, extended by zero to the
left of the cut. The construction is defined for every continuous input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {a b : ℝ}

def futureTail (r : Icc a b) (w : VectorPath a b ι) : VectorPath a b ι := w-stoppedAt r w

def extendFuture (r : Icc a b) (v : VectorPath r.val b ι) : VectorPath a b ι :=
  ⟨fun t => forcingExtension r.property.2 v t.val,
    (forcingExtension r.property.2 v).continuous.comp continuous_subtype_val⟩

theorem measurable_extendFuture (r : Icc a b) : Measurable (extendFuture (ι:=ι) r) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval _

theorem futureTail_eq_extendFuture (r : Icc a b) (w : VectorPath a b ι) :
    futureTail r w=extendFuture r (vectorFuture r.property.1 r.property.2 w) := by
  apply ContinuousMap.ext
  intro t
  change w t-w (min t r)=
    (vectorFuture r.property.1 r.property.2 w) (projIcc r.val b r.property.2 t.val)
  change w t-w (min t r)=
    w ⟨(projIcc r.val b r.property.2 t.val).val,(r.property.1.trans (projIcc r.val b r.property.2 t.val).property.1),
      (projIcc r.val b r.property.2 t.val).property.2⟩-w r
  by_cases htr : t≤r
  · have hPoint : (⟨(projIcc r.val b r.property.2 t.val).val,
        r.property.1.trans (projIcc r.val b r.property.2 t.val).property.1,
        (projIcc r.val b r.property.2 t.val).property.2⟩ : Icc a b)=r := by
      apply Subtype.ext
      simp only [projIcc]
      rw [min_eq_right t.property.2,max_eq_left (show t.val≤r.val from htr)]
    rw [min_eq_left htr,hPoint,sub_self,sub_self]
  · have hrt : r≤t:=le_of_not_ge htr
    have hPoint : (⟨(projIcc r.val b r.property.2 t.val).val,
        r.property.1.trans (projIcc r.val b r.property.2 t.val).property.1,
        (projIcc r.val b r.property.2 t.val).property.2⟩ : Icc a b)=t := by
      apply Subtype.ext
      simp only [projIcc]
      rw [min_eq_right t.property.2,max_eq_right (show r.val≤t.val from hrt)]
    rw [min_eq_right hrt,hPoint]

theorem measurable_futureTail (r : Icc a b) : Measurable (futureTail (ι:=ι) r) :=
  measurable_id.sub (continuous_stoppedAt.measurable.comp (measurable_id.prodMk measurable_const))

theorem vectorPathLaw_future (hab : a≤b) (r : Icc a b) :
    (vectorPathLaw hab ι).map (vectorFuture r.property.1 r.property.2)=vectorPathLaw r.property.2 ι := by
  have H:=congrArg (fun P : Measure (VectorPath a r.val ι × VectorPath r.val b ι) => P.map Prod.snd)
    (vectorPathLaw_cut (ι:=ι) r.property.1 r.property.2)
  rw [Measure.map_map measurable_snd ((measurable_vectorPast r.property.2).prodMk
    (measurable_vectorFuture r.property.1 r.property.2)),Measure.map_snd_prod,measure_univ,one_smul] at H
  exact H

theorem vectorPathLaw_futureTail (hab : a≤b) (r : Icc a b) :
    (vectorPathLaw hab ι).map (futureTail r)=
      (vectorPathLaw r.property.2 ι).map (extendFuture r) := by
  rw [← vectorPathLaw_future hab r,Measure.map_map (measurable_extendFuture r)
    (measurable_vectorFuture r.property.1 r.property.2)]
  congr 1
  exact funext (futureTail_eq_extendFuture r)

end SqrtDiffusion.CurrentMatching.Stopped
