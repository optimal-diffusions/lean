import SqrtDiffusion.Algorithm.Execution.CanonicalPicardJacobian

/-! # Actual Picard perturbations of Euler and their derivatives

These are exact identities. The Frobenius, signed trace and injectivity
estimates needed for later-row density transport remain separate suppliers. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h : ℝ)

def finePicardPerturbation (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  canonicalFinePicard prior hJ s h k u z - Posterior.eulerMap prior s (u-s) z

def coarsePicardPerturbation (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  canonicalCoarsePicard prior hJ s h k u z - Posterior.eulerMap prior s (u-s) z

def finePicardPerturbationDeriv (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  canonicalFineJacobian prior hJ s h k u z - Posterior.eulerJacobian prior s (u-s) z

def coarsePicardPerturbationDeriv (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  canonicalCoarseJacobian prior hJ s h k u z - Posterior.eulerJacobian prior s (u-s) z

theorem canonicalFinePicard_eq_euler_add (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    canonicalFinePicard prior hJ s h k u z =
      Posterior.eulerMap prior s (u-s) z + finePicardPerturbation prior hJ s h k u z := by
  unfold finePicardPerturbation
  abel

theorem canonicalCoarsePicard_eq_euler_add (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    canonicalCoarsePicard prior hJ s h k u z =
      Posterior.eulerMap prior s (u-s) z + coarsePicardPerturbation prior hJ s h k u z := by
  unfold coarsePicardPerturbation
  abel

theorem hasFDerivAt_finePicardPerturbation (hp : MemLp id 2 prior)
    (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (finePicardPerturbation prior hJ s h k u)
      (finePicardPerturbationDeriv prior hJ s h k u z) z :=
  (hasFDerivAt_canonicalFinePicard prior hJ s h hp k u z).sub
    (Posterior.hasFDerivAt_eulerMap prior hp s (u-s) z)

theorem hasFDerivAt_coarsePicardPerturbation (hp : MemLp id 2 prior)
    (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (coarsePicardPerturbation prior hJ s h k u)
      (coarsePicardPerturbationDeriv prior hJ s h k u z) z :=
  (hasFDerivAt_canonicalCoarsePicard prior hJ s h hp k u z).sub
    (Posterior.hasFDerivAt_eulerMap prior hp s (u-s) z)

theorem hasFDerivWithinAt_finePicardPerturbation (hp : MemLp id 2 prior)
    (k : ℕ) (u : ℝ) (S : Set (EuclideanSpace ℝ ι)) (z : EuclideanSpace ℝ ι) :
    HasFDerivWithinAt (finePicardPerturbation prior hJ s h k u)
      (finePicardPerturbationDeriv prior hJ s h k u z) S z :=
  (hasFDerivAt_finePicardPerturbation prior hJ s h hp k u z).hasFDerivWithinAt

theorem hasFDerivWithinAt_coarsePicardPerturbation (hp : MemLp id 2 prior)
    (k : ℕ) (u : ℝ) (S : Set (EuclideanSpace ℝ ι)) (z : EuclideanSpace ℝ ι) :
    HasFDerivWithinAt (coarsePicardPerturbation prior hJ s h k u)
      (coarsePicardPerturbationDeriv prior hJ s h k u z) S z :=
  (hasFDerivAt_coarsePicardPerturbation prior hJ s h hp k u z).hasFDerivWithinAt

theorem measurable_finePicardPerturbation (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ) :
    Measurable (finePicardPerturbation prior hJ s h k u) :=
  (measurable_canonicalFinePicard prior hJ s h hp k u).sub
    (Posterior.measurable_eulerMap prior hp s (u-s))

theorem measurable_coarsePicardPerturbation (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ) :
    Measurable (coarsePicardPerturbation prior hJ s h k u) :=
  (measurable_canonicalCoarsePicard prior hJ s h hp k u).sub
    (Posterior.measurable_eulerMap prior hp s (u-s))

theorem finePicardPerturbation_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    finePicardPerturbation prior hJ s h 0 u z = 0 := sub_self _

theorem coarsePicardPerturbation_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    coarsePicardPerturbation prior hJ s h 0 u z = 0 := sub_self _

theorem finePicardPerturbationDeriv_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    finePicardPerturbationDeriv prior hJ s h 0 u z = 0 := sub_self _

theorem coarsePicardPerturbationDeriv_zero (u : ℝ) (z : EuclideanSpace ℝ ι) :
    coarsePicardPerturbationDeriv prior hJ s h 0 u z = 0 := sub_self _

end SqrtDiffusion.Algorithm.Execution
