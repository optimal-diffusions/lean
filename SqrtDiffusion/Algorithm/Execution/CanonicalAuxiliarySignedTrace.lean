import SqrtDiffusion.Algorithm.Execution.CanonicalSignedTrace

/-! # Exact signed trace for the original auxiliary map and its segments

The old potential values, DCT-I weights, mode, sign and source scale are
unchanged. This proves finite linear transport, not a uniform trace estimate,
auxiliary Jacobian smallness, density domination or auxiliary injectivity.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar : ℝ)

/-- The actual endpoint-weighted DCT-I commutes with the signed combination. -/
theorem signedTrace_lobattoChebyshevCoefficient (N : ℕ)
    (f : Fin (N+1) → EuclideanSpace ℝ ι)
    (D : Fin (N+1) → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (r : EuclideanSpace ℝ ι) (a : Fin (N+1)) :
    ⟪r, lobattoChebyshevCoefficient N f a⟫ -
      Channel.operatorTrace (lobattoChebyshevCoefficient N D a) =
    lobattoChebyshevCoefficient N (fun j => ⟪r,f j⟫ - Channel.operatorTrace (D j)) a := by
  simp only [lobattoChebyshevCoefficient, inner_smul_right, inner_sum, map_smul, map_sum,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- The actual auxiliary perturbation transports the old row's explicit nodal trace data. -/
theorem coarseAuxPerturbation_signedTrace (hp : MemLp id 2 prior) (hh : 0 < h)
    (k : Fin J × HullIndex J) (z : EuclideanSpace ℝ ι) :
    ⟪z-Channel.posteriorMean prior s z, coarseAuxPerturbation prior hJ s h Cstar k z⟫ -
      Channel.operatorTrace (coarseAuxPerturbationDeriv prior hJ s h Cstar k z) =
    (hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(26/25:ℝ)^k.2.1.2.val)) *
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
    HasFDerivAt (fun y => θ • coarseAuxPerturbation prior hJ s h Cstar k y)
      (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar k z) z :=
  (hasFDerivAt_coarseAuxPerturbation prior hJ s h Cstar hp k z).const_smul θ

/-- The signed-trace identity holds throughout the whole Euler-to-auxiliary segment.
It is valid for every real θ, and hence in particular for 0≤θ≤1. -/
theorem coarseAuxSegmentPerturbation_signedTrace (hp : MemLp id 2 prior) (hh : 0 < h)
    (k : Fin J × HullIndex J) (θ : ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪z-Channel.posteriorMean prior s z, θ • coarseAuxPerturbation prior hJ s h Cstar k z⟫ -
      Channel.operatorTrace (θ • coarseAuxPerturbationDeriv prior hJ s h Cstar k z) =
    θ * ((hullAuxSign k.2.2 * (Cstar*h*(J:ℝ)^2*(26/25:ℝ)^k.2.1.2.val)) *
      lobattoChebyshevCoefficient (J-1)
        (fun j => canonicalCoarseTraceData prior hJ s h k.1.val
          (coarseNode hJ s h k.2.1.1 (Fin.cast (by omega) j)) z)
        (Fin.cast (by omega) k.2.1.2)) := by
  rw [inner_smul_right, map_smul, smul_eq_mul, ← mul_sub,
    coarseAuxPerturbation_signedTrace prior hJ s h Cstar hp hh k z]

end SqrtDiffusion.Algorithm.Execution
