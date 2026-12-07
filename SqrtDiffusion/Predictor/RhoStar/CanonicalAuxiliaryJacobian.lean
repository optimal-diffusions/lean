import SqrtDiffusion.Algorithm.Execution.CanonicalPicardJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Algorithm.Execution.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The actual old-array auxiliary coefficient and its derivative

The finite DCT-I weights and the source scale are used exactly once. No
numerical derivative bound, injectivity or density statement is supplied. -/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar : ℝ)

def coarsePotentialPointDeriv (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Posterior.eulerJacobian prior s (3*h) z +
    (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^k.2.1.2.val)) •
      coarsePotentialCoefficientDeriv prior hJ s h k.1 z k.2.1.1 k.2.1.2

theorem coarsePotentialPoint_eq_euler_coefficient (k : Fin J × Posterior.HullIndex J)
    (z : EuclideanSpace ℝ ι) :
    coarsePotentialPoint cρ hJ prior s h Cstar z k = Posterior.eulerMap prior s (3*h) z +
      (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^k.2.1.2.val)) •
        coarseCoefficient hJ (coarsePotentialValues hJ prior s h z k.1) k.2.1.1 k.2.1.2 := by
  simp only [coarsePotentialPoint, coarseAuxPoint, directEulerCurve,
    add_sub_cancel_left, Posterior.eulerMap]

theorem hasFDerivAt_coarsePotentialPoint (hp : MemLp id 2 prior)
    (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun v => coarsePotentialPoint cρ hJ prior s h Cstar v k)
      (coarsePotentialPointDeriv cρ prior hJ s h Cstar k z) z := by
  simp only [coarsePotentialPoint_eq_euler_coefficient, coarsePotentialPointDeriv]
  exact (Posterior.hasFDerivAt_eulerMap prior hp s (3*h) z).add
    ((hasFDerivAt_coarsePotentialCoefficient prior hJ s h hp k.1 z k.2.1.1 k.2.1.2).const_smul (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^k.2.1.2.val)))

end SqrtDiffusion.RhoStar
