import SqrtDiffusion.CurrentMatching.Stopped.PhysicalEnergy

/-! Measurability of the actual variable-horizon physical energy follows
from the literal normalized stopped energy and the affine equivalence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3General
variable {ι : Type*} [Fintype ι] {h eta : ℝ}

theorem measurable_physicalStoppedEnergy (hh : 0≤h) (heta : 0<eta) (x : EuclideanSpace ℝ ι)
    {R : ℝ} (hR : 0<R) (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g)) :
    Measurable (physicalStoppedEnergy hh R f g) := by
  let e:=physicalPathEquiv (a:=0) (b:=h) eta heta x
  let tau : Unit × VectorPath 0 h ι → WithTop (Icc 0 h):=fun w => (clippedTime hh (physicalExit hh eta x R) w : WithTop (Icc 0 h))
  have hTau:=isStoppingTime_clippedTime hh (physicalExit (H:=Unit) hh eta x R) (isStoppingTime_physicalExit (H:=Unit) hh eta x hR)
  have hE : Measurable (stoppedEnergy (τ:=tau) (canonicalDriftCoefficient eta x f) (canonicalDriftCoefficient eta x g)) :=
    (measurable_stoppedEnergy hh hTau (isProgressive_canonicalDriftCoefficient hh eta x f hfm)
      (isProgressive_canonicalDriftCoefficient hh eta x g hgm)).mono hTau.measurableSpace_le le_rfl
  have hEq : physicalStoppedEnergy hh R f g=
      fun w => (2*eta)*stoppedEnergy (τ:=tau) (canonicalDriftCoefficient eta x f) (canonicalDriftCoefficient eta x g) (e.symm w) := by
    funext w
    have H:=stoppedEnergy_physical_scale hh heta x R f g (e.symm w)
    rw [show physicalPathEquiv eta heta x (e.symm w)=w from e.apply_symm_apply w] at H
    change stoppedEnergy (τ:=tau) (canonicalDriftCoefficient eta x f) (canonicalDriftCoefficient eta x g) (e.symm w)=_ at H
    have hn : 2*eta≠0:=by positivity
    field_simp [hn] at H
    nlinarith
  rw [hEq]
  exact (hE.comp e.symm.measurable).const_mul (2*eta)

end SqrtDiffusion.CurrentMatching.Stopped
