import SqrtDiffusion.Algorithm.Execution.CanonicalAuxiliaryJacobian

/-! # The literal auxiliary perturbation and its genuine derivative

The auxiliary map differs from the next stored Picard curve. Even row zero
has no general zero-perturbation assertion. Numerical transport gates remain open. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar : ℝ)

def coarseAuxPerturbation (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  coarsePotentialPoint hJ prior s h Cstar z k - Posterior.eulerMap prior s (3*h) z

def coarseAuxPerturbationDeriv (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  coarsePotentialPointDeriv prior hJ s h Cstar k z - Posterior.eulerJacobian prior s (3*h) z

theorem coarsePotentialPoint_eq_euler_add (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    coarsePotentialPoint hJ prior s h Cstar z k =
      Posterior.eulerMap prior s (3*h) z + coarseAuxPerturbation prior hJ s h Cstar k z := by
  unfold coarseAuxPerturbation
  abel

theorem coarseAuxPerturbation_eq_coefficient (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    coarseAuxPerturbation prior hJ s h Cstar k z =
      (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(26/25:ℝ)^k.2.1.2.val)) •
        coarseCoefficient hJ (coarsePotentialValues hJ prior s h z k.1) k.2.1.1 k.2.1.2 := by
  rw [coarseAuxPerturbation, coarsePotentialPoint_eq_euler_coefficient]
  abel

theorem coarseAuxPerturbationDeriv_eq_coefficient (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    coarseAuxPerturbationDeriv prior hJ s h Cstar k z =
      (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(26/25:ℝ)^k.2.1.2.val)) •
        coarsePotentialCoefficientDeriv prior hJ s h k.1 z k.2.1.1 k.2.1.2 := by
  unfold coarseAuxPerturbationDeriv coarsePotentialPointDeriv
  abel

theorem hasFDerivAt_coarseAuxPerturbation (hp : MemLp id 2 prior)
    (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (coarseAuxPerturbation prior hJ s h Cstar k)
      (coarseAuxPerturbationDeriv prior hJ s h Cstar k z) z :=
  (hasFDerivAt_coarsePotentialPoint prior hJ s h Cstar hp k z).sub
    (Posterior.hasFDerivAt_eulerMap prior hp s (3*h) z)

theorem hasFDerivWithinAt_coarseAuxPerturbation (hp : MemLp id 2 prior)
    (k : Fin J × Posterior.HullIndex J) (S : Set (EuclideanSpace ℝ ι)) (z : EuclideanSpace ℝ ι) :
    HasFDerivWithinAt (coarseAuxPerturbation prior hJ s h Cstar k)
      (coarseAuxPerturbationDeriv prior hJ s h Cstar k z) S z :=
  (hasFDerivAt_coarseAuxPerturbation prior hJ s h Cstar hp k z).hasFDerivWithinAt

theorem continuous_coarseAuxPerturbation (hp : MemLp id 2 prior)
    (k : Fin J × Posterior.HullIndex J) :
    Continuous (coarseAuxPerturbation prior hJ s h Cstar k) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hasFDerivAt_coarseAuxPerturbation prior hJ s h Cstar hp k z).continuousAt

theorem measurable_coarseAuxPerturbation (hp : MemLp id 2 prior)
    (k : Fin J × Posterior.HullIndex J) :
    Measurable (coarseAuxPerturbation prior hJ s h Cstar k) :=
  (continuous_coarseAuxPerturbation prior hJ s h Cstar hp k).measurable

end SqrtDiffusion.Algorithm.Execution
