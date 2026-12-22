import SqrtDiffusion.CurrentMatching.Stopped.Exhaustion

/-! Equal frozen laws have the same exit mass and full-path TV distance
at most twice that common mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {h R : ℝ}

theorem physicalFreeze_exit_invariant (hh : 0≤h) (hR : 0<R) (w : VectorPath 0 h ι) :
    (R≤‖physicalFreeze hh R w‖) ↔ R≤‖w‖ := by
  have H:=freeze_stopping hh (canonicalSpatialExit hh R) (isStoppingTime_canonicalSpatialExit hh hR) ((),w)
  have H' : canonicalSpatialExit hh R ((),physicalFreeze hh R w)=canonicalSpatialExit hh R ((),w):=H
  have Hne:=congrArg (fun t : WithTop (Icc 0 h) => t≠⊤) H'
  simpa only [ne_eq,canonicalSpatialExit_top_iff hh hR,not_lt] using Iff.of_eq Hne

theorem frozen_laws_common_exit_mass (hh : 0≤h) (hR : 0<R)
    (P Q : Measure (VectorPath 0 h ι))
    (hLaw : P.map (physicalFreeze hh R)=Q.map (physicalFreeze hh R)) :
    P.real {w | R≤‖w‖}=Q.real {w | R≤‖w‖} := by
  have hTail : MeasurableSet {w : VectorPath 0 h ι | R≤‖w‖}:=measurableSet_le measurable_const measurable_id.norm
  have hSet : (physicalFreeze hh R)⁻¹' {w : VectorPath 0 h ι | R≤‖w‖}={w | R≤‖w‖} := by
    ext w
    exact physicalFreeze_exit_invariant hh hR w
  have H:=congrArg (fun μ : Measure (VectorPath 0 h ι) => μ.real {w | R≤‖w‖}) hLaw
  simpa only [measureReal_def,Measure.map_apply (measurable_physicalFreeze hh hR) hTail,hSet] using H

theorem tv_le_two_exit_of_frozen_eq (hh : 0≤h) (hR : 0<R)
    (P Q : Measure (VectorPath 0 h ι)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hLaw : P.map (physicalFreeze hh R)=Q.map (physicalFreeze hh R)) :
    SqrtDiffusion.totalVariationDistance P Q≤2*P.real {w | R≤‖w‖} := by
  have hMass:=frozen_laws_common_exit_mass hh hR P Q hLaw
  have hZero : SqrtDiffusion.totalVariationDistance (frozenLaw hh R hR P) (frozenLaw hh R hR Q)≤0 := by
    apply SqrtDiffusion.totalVariationDistance_le_of_forall
    intro E _hE
    change |(P.map (physicalFreeze hh R)).real E-(Q.map (physicalFreeze hh R)).real E|≤0
    rw [hLaw,sub_self,abs_zero]
  have H:=(SqrtDiffusion.totalVariationDistance_triangle P (frozenLaw hh R hR P) Q).trans
    (add_le_add le_rfl (SqrtDiffusion.totalVariationDistance_triangle (frozenLaw hh R hR P) (frozenLaw hh R hR Q) Q))
  rw [SqrtDiffusion.totalVariationDistance_comm P (frozenLaw hh R hR P)] at H
  have hP:=tv_frozenLaw_le hh R hR P
  have hQ:=tv_frozenLaw_le hh R hR Q
  rw [← hMass] at hQ
  linarith

end SqrtDiffusion.CurrentMatching.Stopped
