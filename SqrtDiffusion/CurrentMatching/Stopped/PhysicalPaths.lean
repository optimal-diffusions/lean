import SqrtDiffusion.CurrentMatching.Stopped.PhysicalExit
import SqrtDiffusion.CurrentMatching.Stopped.Cap
import SqrtDiffusion.CurrentMatching.Stopped.EntropyRecovery

/-! Measurable equivalence between the physical state path and its actual
normalized coordinate. Freezing commutes with this affine change of units. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {a b : ℝ}

def physicalPathEquiv (eta : ℝ) (heta : 0<eta) (x : EuclideanSpace ℝ ι) :
    (Unit × VectorPath a b ι) ≃ᵐ VectorPath a b ι where
  toFun omega:=ContinuousMap.const _ x+Real.sqrt (2*eta) • omega.2
  invFun w:=((),(Real.sqrt (2*eta))⁻¹ • (w-ContinuousMap.const _ x))
  left_inv omega:=by
    have hs : Real.sqrt (2*eta)≠0:=(Real.sqrt_pos.2 (by positivity)).ne'
    refine Prod.ext (Subsingleton.elim _ _) ?_
    apply ContinuousMap.ext
    intro t
    change (Real.sqrt (2*eta))⁻¹ • (x+Real.sqrt (2*eta) • omega.2 t-x)=omega.2 t
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hs,one_smul]
  right_inv w:=by
    have hs : Real.sqrt (2*eta)≠0:=(Real.sqrt_pos.2 (by positivity)).ne'
    apply ContinuousMap.ext
    intro t
    change x+Real.sqrt (2*eta) • ((Real.sqrt (2*eta))⁻¹ • (w t-x))=w t
    rw [smul_smul,mul_inv_cancel₀ hs,one_smul,add_sub_cancel]
  measurable_toFun:=measurable_const.add (measurable_snd.const_smul (Real.sqrt (2*eta)))
  measurable_invFun:=measurable_const.prodMk ((measurable_id.sub measurable_const).const_smul ((Real.sqrt (2*eta))⁻¹))

theorem klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (e : X ≃ᵐ Y) :
    klDiv (P.map e) (Q.map e)=klDiv P Q := by
  apply le_antisymm (klDiv_map_le P Q e.measurable)
  have H:=klDiv_map_le (P.map e) (Q.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,Measure.map_map e.symm.measurable e.measurable] at H
  simpa only [e.symm_comp_self,Measure.map_id] using H

def physicalFreeze (hab : a≤b) (R : ℝ) (w : VectorPath a b ι) : VectorPath a b ι :=
  (freeze hab (canonicalSpatialExit hab R) ((),w)).2

theorem measurable_physicalFreeze (hab : a≤b) {R : ℝ} (hR : 0<R) :
    Measurable (physicalFreeze (ι:=ι) hab R) :=
  ((measurable_freeze hab (canonicalSpatialExit hab R) (isStoppingTime_canonicalSpatialExit hab hR)).comp
    (measurable_const.prodMk measurable_id)).snd

theorem physicalPathEquiv_freeze (hab : a≤b) (eta : ℝ) (heta : 0<eta) (x : EuclideanSpace ℝ ι)
    (R : ℝ) (omega : Unit × VectorPath a b ι) :
    physicalPathEquiv (a:=a) (b:=b) eta heta x (freeze hab (physicalExit hab eta x R) omega)=
      physicalFreeze hab R (physicalPathEquiv eta heta x omega) := by
  apply ContinuousMap.ext
  intro t
  rfl

theorem physicalPathEquiv_freeze_clipped (hab : a≤b) (eta : ℝ) (heta : 0<eta) (x : EuclideanSpace ℝ ι)
    (R : ℝ) (omega : Unit × VectorPath a b ι) :
    physicalPathEquiv (a:=a) (b:=b) eta heta x
        (freeze hab (fun w => (clippedTime hab (physicalExit hab eta x R) w : WithTop (Icc a b))) omega)=
      physicalFreeze hab R (physicalPathEquiv eta heta x omega) := by
  rw [freeze_clippedTime]
  exact physicalPathEquiv_freeze hab eta heta x R omega

end SqrtDiffusion.CurrentMatching.Stopped
