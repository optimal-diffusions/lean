import SqrtDiffusion.Algorithm.Execution.CanonicalPicardJacobian
import SqrtDiffusion.Algorithm.Execution.CoarsePotentialPoints

/-! # The actual old-array auxiliary coefficient and its derivative

The finite DCT-I weights and the source scale are used exactly once. No
numerical derivative bound, injectivity or density statement is supplied. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar : ℝ)

/-- Derivative of the centered field sampled on the old kth Picard row. -/
def coarsePotentialValuesDeriv (k : Fin J) (z : EuclideanSpace ℝ ι) (i j : Fin J) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Channel.posteriorCovariance prior (coarseNode hJ s h i j)
    (canonicalCoarsePicard prior hJ s h k.val (coarseNode hJ s h i j) z)).comp
      (canonicalCoarseJacobian prior hJ s h k.val (coarseNode hJ s h i j) z) -
        Real.exp (coarseNode hJ s h i j-s) • Channel.posteriorCovariance prior s z

/-- The same DCT-I finite sum, now with continuous linear map values. -/
def coarsePotentialCoefficientDeriv (k : Fin J) (z : EuclideanSpace ℝ ι) (i r : Fin J) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  lobattoChebyshevCoefficient (J-1)
    (fun j => coarsePotentialValuesDeriv prior hJ s h k z i (Fin.cast (by omega) j))
    (Fin.cast (by omega) r)

def coarsePotentialPointDeriv (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Posterior.eulerJacobian prior s (3*h) z +
    (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(26/25:ℝ)^k.2.1.2.val)) •
      coarsePotentialCoefficientDeriv prior hJ s h k.1 z k.2.1.1 k.2.1.2

theorem coarsePotentialValues_apply (k : Fin J) (z : EuclideanSpace ℝ ι) (i j : Fin J) :
    coarsePotentialValues hJ prior s h z k i j =
      Channel.posteriorMean prior (coarseNode hJ s h i j)
        (canonicalCoarsePicard prior hJ s h k.val (coarseNode hJ s h i j) z) -
          Real.exp (coarseNode hJ s h i j-s) • Channel.posteriorMean prior s z := by
  rw [coarsePotentialValues_source]
  rfl

theorem coarsePotentialPoint_eq_euler_coefficient (k : Fin J × Posterior.HullIndex J)
    (z : EuclideanSpace ℝ ι) :
    coarsePotentialPoint hJ prior s h Cstar z k = Posterior.eulerMap prior s (3*h) z +
      (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(26/25:ℝ)^k.2.1.2.val)) •
        coarseCoefficient hJ (coarsePotentialValues hJ prior s h z k.1) k.2.1.1 k.2.1.2 := by
  simp only [coarsePotentialPoint, coarseAuxPoint, directEulerCurve,
    add_sub_cancel_left, Posterior.eulerMap]

theorem hasFDerivAt_coarsePotentialValues (hp : MemLp id 2 prior)
    (k : Fin J) (z : EuclideanSpace ℝ ι) (i j : Fin J) :
    HasFDerivAt (fun v => coarsePotentialValues hJ prior s h v k i j)
      (coarsePotentialValuesDeriv prior hJ s h k z i j) z := by
  simp only [coarsePotentialValues_apply, coarsePotentialValuesDeriv]
  exact ((Channel.hasFDerivAt_posteriorMean prior hp _ _).comp z
    (hasFDerivAt_canonicalCoarsePicard prior hJ s h hp k.val _ z)).sub
      ((Channel.hasFDerivAt_posteriorMean prior hp s z).const_smul (Real.exp (coarseNode hJ s h i j-s)))

theorem hasFDerivAt_coarsePotentialCoefficient (hp : MemLp id 2 prior)
    (k : Fin J) (z : EuclideanSpace ℝ ι) (i r : Fin J) :
    HasFDerivAt (fun v => coarseCoefficient hJ (coarsePotentialValues hJ prior s h v k) i r)
      (coarsePotentialCoefficientDeriv prior hJ s h k z i r) z := by
  unfold coarseCoefficient coarsePotentialCoefficientDeriv lobattoChebyshevCoefficient
  exact (HasFDerivAt.fun_sum (fun (j : Fin (J-1+1)) _ =>
    (hasFDerivAt_coarsePotentialValues prior hJ s h hp k z i (Fin.cast (by omega) j)).const_smul (lobattoSampleWeight (J-1) j * lobattoChebyshevValue (J-1) (Fin.cast (by omega) r) j))).const_smul (2 / (J-1 : ℕ) * lobattoModeWeight (J-1) (Fin.cast (by omega) r))

theorem hasFDerivAt_coarsePotentialPoint (hp : MemLp id 2 prior)
    (k : Fin J × Posterior.HullIndex J) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun v => coarsePotentialPoint hJ prior s h Cstar v k)
      (coarsePotentialPointDeriv prior hJ s h Cstar k z) z := by
  simp only [coarsePotentialPoint_eq_euler_coefficient, coarsePotentialPointDeriv]
  exact (Posterior.hasFDerivAt_eulerMap prior hp s (3*h) z).add
    ((hasFDerivAt_coarsePotentialCoefficient prior hJ s h hp k.1 z k.2.1.1 k.2.1.2).const_smul (Posterior.hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(26/25:ℝ)^k.2.1.2.val)))

theorem continuous_coarsePotentialPoint (hp : MemLp id 2 prior)
    (k : Fin J × Posterior.HullIndex J) :
    Continuous (fun z => coarsePotentialPoint hJ prior s h Cstar z k) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hasFDerivAt_coarsePotentialPoint prior hJ s h Cstar hp k z).continuousAt

end SqrtDiffusion.Algorithm.Execution
