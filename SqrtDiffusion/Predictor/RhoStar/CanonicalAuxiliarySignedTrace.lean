import SqrtDiffusion.Algorithm.Execution.CanonicalSignedTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Algorithm.Execution.CanonicalAuxiliarySignedTrace
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Exact signed trace for the original auxiliary map and its segments

The old potential values, DCT-I weights, mode, sign and source scale are
unchanged. This proves finite linear transport, not a uniform trace estimate,
auxiliary Jacobian smallness, density domination or auxiliary injectivity.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar : ℝ)

/-- The actual auxiliary perturbation transports the old row's explicit nodal trace data. -/
theorem coarseAuxPerturbation_signedTrace (hp : MemLp id 2 prior) (hh : 0 < h)
    (k : Fin J × HullIndex J) (z : EuclideanSpace ℝ ι) :
    ⟪z-Channel.posteriorMean prior s z, coarseAuxPerturbation cρ prior hJ s h Cstar k z⟫ -
      Channel.operatorTrace (coarseAuxPerturbationDeriv cρ prior hJ s h Cstar k z) =
    (hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^k.2.1.2.val)) *
      lobattoChebyshevCoefficient (J-1)
        (fun j => canonicalCoarseTraceData prior hJ s h k.1.val
          (coarseNode hJ s h k.2.1.1 (Fin.cast (by omega) j)) z)
        (Fin.cast (by omega) k.2.1.2) := by
  rw [coarseAuxPerturbation_eq_coefficient, coarseAuxPerturbationDeriv_eq_coefficient,
    inner_smul_right, map_smul, smul_eq_mul, ← mul_sub]
  congr 1
  unfold coarseCoefficient coarsePotentialCoefficientDeriv
  rw [signedTrace_lobattoChebyshevCoefficient]
  congr 1
  funext j
  change ⟪z-Channel.posteriorMean prior s z,
      coarsePotentialValues hJ prior s h z k.1 k.2.1.1 (Fin.cast (by omega) j)⟫ - _ = _
  rw [coarsePotentialValues_apply]
  exact canonicalCoarseField_signedTrace prior hJ s h hp k.1.val _
    (directCoarseNode_ne_start hJ s h hh (k.2.1.1, Fin.cast (by omega) j)) z

/-- Every segment from Euler to the auxiliary point has the same genuine scaled derivative. -/
theorem hasFDerivAt_coarseAuxSegmentPerturbation (hp : MemLp id 2 prior)
    (k : Fin J × HullIndex J) (θ : ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y => θ • coarseAuxPerturbation cρ prior hJ s h Cstar k y)
      (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar k z) z :=
  (hasFDerivAt_coarseAuxPerturbation cρ prior hJ s h Cstar hp k z).const_smul θ

/-- The signed-trace identity holds throughout the whole Euler-to-auxiliary segment.
It is valid for every real θ, and hence in particular for 0≤θ≤1. -/
theorem coarseAuxSegmentPerturbation_signedTrace (hp : MemLp id 2 prior) (hh : 0 < h)
    (k : Fin J × HullIndex J) (θ : ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪z-Channel.posteriorMean prior s z, θ • coarseAuxPerturbation cρ prior hJ s h Cstar k z⟫ -
      Channel.operatorTrace (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar k z) =
    θ * ((hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(rhoJ cρ J)^k.2.1.2.val)) *
      lobattoChebyshevCoefficient (J-1)
        (fun j => canonicalCoarseTraceData prior hJ s h k.1.val
          (coarseNode hJ s h k.2.1.1 (Fin.cast (by omega) j)) z)
        (Fin.cast (by omega) k.2.1.2)) := by
  rw [inner_smul_right, map_smul, smul_eq_mul, ← mul_sub,
    coarseAuxPerturbation_signedTrace cρ prior hJ s h Cstar hp hh k z]

end SqrtDiffusion.RhoStar
