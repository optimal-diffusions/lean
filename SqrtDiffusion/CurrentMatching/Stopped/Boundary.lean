import SqrtDiffusion.CurrentMatching.Stopped.PhysicalEnergy
import SqrtDiffusion.Diffusion.WeakAdditiveSolution

/-! Immediate exit, no exit and the singleton interval are explicit
consequences of the literal physical stopping rule. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {h R : ℝ}

theorem physicalStopTime_immediate (hh : 0≤h) (hR : 0<R) (w : VectorPath 0 h ι)
    (hOutside : R≤‖w ⟨0,le_rfl,hh⟩‖) : physicalStopTime hh R w=⟨0,le_rfl,hh⟩ := by
  have hPast : R≤‖vectorPast (a:=0) (b:=h) hh w‖ := by
    exact hOutside.trans ((vectorPast (a:=0) (b:=h) hh w).norm_coe_le_norm ⟨0,le_rfl,le_rfl⟩)
  have hHit : canonicalSpatialExit hh R ((),w)≤(⟨0,le_rfl,hh⟩ : Icc 0 h) :=
    (canonicalSpatialExit_le_iff hh hR ⟨0,le_rfl,hh⟩ ((),w)).2 hPast
  have hTime : (physicalStopTime hh R w : WithTop (Icc 0 h))≤canonicalSpatialExit hh R ((),w) := by
    rw [physicalStopTime,clippedTime_coe]
    exact min_le_left _ _
  apply le_antisymm ((WithTop.coe_le_coe).1 (hTime.trans hHit))
  exact (physicalStopTime hh R w).property.1

theorem physicalFreeze_immediate (hh : 0≤h) (hR : 0<R) (w : VectorPath 0 h ι)
    (hOutside : R≤‖w ⟨0,le_rfl,hh⟩‖) :
    physicalFreeze hh R w=ContinuousMap.const _ (w ⟨0,le_rfl,hh⟩) := by
  have hT:=physicalStopTime_immediate hh hR w hOutside
  apply ContinuousMap.ext
  intro t
  change w (min t (physicalStopTime hh R w))=w ⟨0,le_rfl,hh⟩
  rw [hT,min_eq_right (show (⟨0,le_rfl,hh⟩ : Icc 0 h)≤t from t.property.1)]

theorem physicalStoppedEnergy_immediate (hh : 0≤h) (hR : 0<R) (w : VectorPath 0 h ι)
    (hOutside : R≤‖w ⟨0,le_rfl,hh⟩‖)
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : physicalStoppedEnergy hh R f g w=0 := by
  unfold physicalStoppedEnergy
  rw [physicalStopTime_immediate hh hR w hOutside]
  exact intervalIntegral.integral_same

theorem physicalFreeze_no_exit (hh : 0≤h) (hR : 0<R) (w : VectorPath 0 h ι) (hInside : ‖w‖<R) :
    physicalFreeze hh R w=w := by
  have H:=freeze_no_exit hh (canonicalSpatialExit hh R)
    ((canonicalSpatialExit_top_iff hh hR ((),w)).2 hInside)
  exact congrArg Prod.snd H

theorem physicalFreeze_singleton (w : VectorPath 0 0 ι) : physicalFreeze (show (0:ℝ)≤0 from le_rfl) R w=w := by
  apply ContinuousMap.ext
  intro t
  change w _=w t
  congr 1
  apply Subtype.ext
  have ht:=t.property
  have hr:=(physicalStopTime (show (0:ℝ)≤0 from le_rfl) R w).property
  change min t.val (physicalStopTime (show (0:ℝ)≤0 from le_rfl) R w).val=t.val
  simp only [show t.val=0 by linarith [ht.1,ht.2],show (physicalStopTime (show (0:ℝ)≤0 from le_rfl) R w).val=0 by linarith [hr.1,hr.2],min_self]

theorem physicalStoppedEnergy_singleton (w : VectorPath 0 0 ι)
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    physicalStoppedEnergy (show (0:ℝ)≤0 from le_rfl) R f g w=0 := by
  have hT : (physicalStopTime (show (0:ℝ)≤0 from le_rfl) R w).val=0 := by
    have H:=(physicalStopTime (show (0:ℝ)≤0 from le_rfl) R w).property
    linarith [H.1,H.2]
  unfold physicalStoppedEnergy
  rw [hT]
  exact intervalIntegral.integral_same

end SqrtDiffusion.CurrentMatching.Stopped
