import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Algorithm.Execution.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # The literal auxiliary perturbation and its genuine derivative

The auxiliary map differs from the next stored Picard curve. Even row zero
has no general zero-perturbation assertion. Numerical transport gates remain open. -/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar : ℝ)

def coarseAuxPerturbation (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  coarsePotentialPoint cρ hJ prior s h Cstar z k - Posterior.eulerMap prior s (3*h) z

def coarseAuxPerturbationDeriv (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  coarsePotentialPointDeriv cρ prior hJ s h Cstar k z - Posterior.eulerJacobian prior s (3*h) z

theorem coarsePotentialPoint_eq_euler_add (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    coarsePotentialPoint cρ hJ prior s h Cstar z k =
      Posterior.eulerMap prior s (3*h) z + coarseAuxPerturbation cρ prior hJ s h Cstar k z := by
  unfold coarseAuxPerturbation
  abel

theorem coarseAuxPerturbation_eq_coefficient (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    coarseAuxPerturbation cρ prior hJ s h Cstar k z =
      (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^k.2.1.2.val)) •
        coarseCoefficient hJ (coarsePotentialValues hJ prior s h z k.1) k.2.1.1 k.2.1.2 := by
  rw [coarseAuxPerturbation, coarsePotentialPoint_eq_euler_coefficient]
  abel

theorem coarseAuxPerturbationDeriv_eq_coefficient (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    coarseAuxPerturbationDeriv cρ prior hJ s h Cstar k z =
      (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^k.2.1.2.val)) •
        coarsePotentialCoefficientDeriv prior hJ s h k.1 z k.2.1.1 k.2.1.2 := by
  unfold coarseAuxPerturbationDeriv coarsePotentialPointDeriv
  abel

theorem hasFDerivAt_coarseAuxPerturbation (hp : MemLp id 2 prior)
    (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (coarseAuxPerturbation cρ prior hJ s h Cstar k)
      (coarseAuxPerturbationDeriv cρ prior hJ s h Cstar k z) z :=
  (hasFDerivAt_coarsePotentialPoint cρ prior hJ s h Cstar hp k z).sub
    (Posterior.hasFDerivAt_eulerMap prior hp s (3*h) z)

theorem continuous_coarseAuxPerturbation (hp : MemLp id 2 prior)
    (k : Fin J × Posterior.HullIndex J) :
    Continuous (coarseAuxPerturbation cρ prior hJ s h Cstar k) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hasFDerivAt_coarseAuxPerturbation cρ prior hJ s h Cstar hp k z).continuousAt

end SqrtDiffusion.RhoStar
