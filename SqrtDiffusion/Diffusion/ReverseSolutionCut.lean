import SqrtDiffusion.Diffusion.ReverseSolutionPath

/-! # Pointwise cuts of the actual solution with one unchanged absolute clock

The future solution is restricted without centering. Its forcing is the centered
Brownian increment, and its initial state is the actual earlier returned point.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b c : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hac : a ≤ c) (hcb : c ≤ b)

theorem reverseSolutionPath_past (x : EuclideanSpace ℝ ι) (w : VectorPath a b ι) :
    forcingRestriction le_rfl hcb
      (reverseSolutionPath prior hD hm heta (hac.trans hcb) (x,w)) =
      reverseSolutionPath prior hD hm heta hac (x,vectorPast (a := a) hcb w) :=
  forcedReversePath_prefix prior hD hm heta (hac.trans hcb) x
    (Real.sqrt (2*eta) • w) ⟨hac,hcb⟩

theorem reverseSolutionPath_cut_value (x : EuclideanSpace ℝ ι) (w : VectorPath a b ι) :
    reverseSolutionPath prior hD hm heta (hac.trans hcb) (x,w) ⟨c,hac,hcb⟩ =
      reverseSolutionPath prior hD hm heta hac (x,vectorPast (a := a) hcb w) ⟨c,hac,le_rfl⟩ :=
  congrArg (fun z : VectorPath a c ι => z ⟨c,hac,le_rfl⟩)
    (reverseSolutionPath_past prior hD hm heta hac hcb x w)

theorem reverseSolutionPath_future (x : EuclideanSpace ℝ ι) (w : VectorPath a b ι) :
    forcingRestriction hac le_rfl
      (reverseSolutionPath prior hD hm heta (hac.trans hcb) (x,w)) =
      reverseSolutionPath prior hD hm heta hcb
        (reverseSolutionPath prior hD hm heta hac (x,vectorPast (a := a) hcb w)
          ⟨c,hac,le_rfl⟩,vectorFuture hac hcb w) := by
  have hr := forcedReversePath_restriction prior hD hm heta (hac.trans hcb) x
    (Real.sqrt (2*eta) • w) hac le_rfl hcb
  change forcingRestriction hac le_rfl
      (reverseSolutionPath prior hD hm heta (hac.trans hcb) (x,w)) = _ at hr
  rw [hr]
  change forcedReversePath prior hD hm heta hcb
    (reverseSolutionPath prior hD hm heta (hac.trans hcb) (x,w) ⟨c,hac,hcb⟩,_) = _
  rw [reverseSolutionPath_cut_value prior hD hm heta hac hcb]
  apply forcedReversePath_eq_of_increments prior hD hm heta hcb
  intro t
  rw [forcingIncrement_apply,forcingIncrement_apply,
    forcingExtension_of_mem hcb _ t.2,forcingExtension_of_mem hcb _ ⟨le_rfl,hcb⟩,
    forcingExtension_of_mem hcb _ t.2,forcingExtension_of_mem hcb _ ⟨le_rfl,hcb⟩]
  change Real.sqrt (2*eta) • w ⟨t,hac.trans t.2.1,t.2.2⟩ -
    Real.sqrt (2*eta) • w ⟨c,hac,hcb⟩ =
      Real.sqrt (2*eta) • (w ⟨t,hac.trans t.2.1,t.2.2⟩-w ⟨c,hac,hcb⟩) -
      Real.sqrt (2*eta) • (w ⟨c,hac,hcb⟩-w ⟨c,hac,hcb⟩)
  simp only [sub_self,smul_zero,sub_zero,smul_sub]

theorem reverseSolutionPath_terminal_cut (x : EuclideanSpace ℝ ι) (w : VectorPath a b ι) :
    reverseSolutionPath prior hD hm heta (hac.trans hcb) (x,w) ⟨b,hac.trans hcb,le_rfl⟩ =
      reverseSolutionPath prior hD hm heta hcb
        (reverseSolutionPath prior hD hm heta hac (x,vectorPast (a := a) hcb w)
          ⟨c,hac,le_rfl⟩,vectorFuture hac hcb w) ⟨b,hcb,le_rfl⟩ :=
  congrArg (fun z : VectorPath c b ι => z ⟨b,hcb,le_rfl⟩)
    (reverseSolutionPath_future prior hD hm heta hac hcb x w)

end SqrtDiffusion.Diffusion
