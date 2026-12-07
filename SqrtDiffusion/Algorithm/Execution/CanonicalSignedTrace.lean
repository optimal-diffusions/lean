import SqrtDiffusion.Algorithm.Execution.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Algorithm.Execution.CanonicalPicardPerturbation
import SqrtDiffusion.Algorithm.Execution.CoarseQueryDomain
import SqrtDiffusion.Posterior.PairJeffreys

/-! # Actual coarse signed-divergence transport

The next candidate and the auxiliary points use the old row. Their finite
scalar maps commute with the signed combination r·f − tr Df. At physical nodes
this combination is the explicit posterior Jeffreys expression, not an assumed
trace bound. The auxiliary scaling, including the endpoint DCT-I weights,
appears exactly once. These identities do not bound the signed-trace sum.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h : ℝ)

/-- The actual old-row centered field, defined for every mathematical iterate. -/
def canonicalCoarseField (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  channelMeanOffset prior s t (canonicalCoarsePicard prior hJ s h k t) z

/-- Genuine derivative in the starting point of the old-row centered field. -/
def canonicalCoarseFieldDeriv (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h k t z)).comp
      (canonicalCoarseJacobian prior hJ s h k t z) -
    Real.exp (t-s) • Channel.posteriorCovariance prior s z

/-- The explicit right-hand side of the manuscript's real-time trace identity.
All terms refer to the actual canonical trajectory and the same latent prior. -/
def canonicalCoarseTraceData (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (t-s) / (Real.exp (t-s)-1) *
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h k t z))).toReal +
    (Real.exp (t-s)+1) / (2*Real.exp (t-s)) * ‖canonicalCoarseField prior hJ s h k t z‖^2 -
    Real.exp (t-s) / (Real.exp (t-s)-1) *
      ⟪coarsePicardPerturbation prior hJ s h k t z, canonicalCoarseField prior hJ s h k t z⟫ -
    (Real.exp (t-s)-1) / (2*Real.exp (t-s)) *
      (Channel.operatorTrace (Channel.posteriorCovariance prior t
          (canonicalCoarsePicard prior hJ s h k t z)) +
        Real.exp (t-s)^2 * Channel.operatorTrace (Channel.posteriorCovariance prior s z)) -
    Channel.operatorTrace ((Channel.posteriorCovariance prior t
      (canonicalCoarsePicard prior hJ s h k t z)).comp
        (canonicalCoarseJacobian prior hJ s h k t z - ContinuousLinearMap.id ℝ _))

theorem hasFDerivAt_canonicalCoarseField (hp : MemLp id 2 prior)
    (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (canonicalCoarseField prior hJ s h k t)
      (canonicalCoarseFieldDeriv prior hJ s h k t z) z :=
  hasFDerivAt_channelMeanOffset prior hp s t
    (hasFDerivAt_canonicalCoarsePicard prior hJ s h hp k t z)

/-- The signed term at any nonstarting real time, with no certificate hypothesis. -/
theorem canonicalCoarseField_signedTrace (hp : MemLp id 2 prior)
    (k : ℕ) (t : ℝ) (ht : t ≠ s) (z : EuclideanSpace ℝ ι) :
    ⟪z-Channel.posteriorMean prior s z, canonicalCoarseField prior hJ s h k t z⟫ -
      Channel.operatorTrace (canonicalCoarseFieldDeriv prior hJ s h k t z) =
        canonicalCoarseTraceData prior hJ s h k t z := by
  have ht := trace_identity prior hp s t ht (canonicalCoarsePicard prior hJ s h k t) z
    (hasFDerivAt_canonicalCoarsePicard prior hJ s h hp k t z).differentiableAt
  rw [(hasFDerivAt_canonicalCoarsePicard prior hJ s h hp k t z).fderiv] at ht
  have hd := (hasFDerivAt_canonicalCoarseField prior hJ s h hp k t z).fderiv
  change fderiv ℝ (channelMeanOffset prior s t (canonicalCoarsePicard prior hJ s h k t)) z = _ at hd
  rw [hd] at ht
  have hdisp : channelPosteriorPairDisplacement prior s t z
      (canonicalCoarsePicard prior hJ s h k t z) =
      coarsePicardPerturbation prior hJ s h k t z := by
    unfold channelPosteriorPairDisplacement coarsePicardPerturbation eulerMap
    abel
  rw [hdisp] at ht
  exact ht

/-- Physical coarse nodes are strictly after the starting point, including endpoints. -/
theorem directCoarseNode_ne_start (hh : 0 < h) (p : Fin J × Fin J) :
    directCoarseNode hJ s h p ≠ s := by
  have hn := coarseNode_time hJ s h hh p.1 p.2
  have hs := directCoarseStartup_pos J hh
  change directCoarseNode hJ s h p ∈ Set.Icc (s+directCoarseStartup J h) (s+h) at hn
  linarith [hn.1]

/-- Finite scalar integration commutes with the signed divergence combination. -/
theorem signedTrace_linOp {P : Type*} [Fintype P] (coeff : P → ℝ → ℝ)
    (f : P → EuclideanSpace ℝ ι)
    (D : P → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (r : EuclideanSpace ℝ ι) (u : ℝ) :
    ⟪r, linOp coeff f u⟫ - Channel.operatorTrace (linOp coeff D u) =
      linOp coeff (fun p => ⟪r,f p⟫ - Channel.operatorTrace (D p)) u := by
  simp only [linOp, inner_sum, inner_smul_right, map_sum, map_smul, smul_eq_mul,
    ← Finset.sum_sub_distrib, mul_sub]

/-- The next canonical correction is precisely the old centered field's scalar operator. -/
theorem coarsePicardPerturbation_succ_linOp (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    coarsePicardPerturbation prior hJ s h (k+1) u z =
      linOp (directCoarseCoeff hJ s h)
        (fun p => canonicalCoarseField prior hJ s h k (directCoarseNode hJ s h p) z) u := by
  simp only [coarsePicardPerturbation, canonicalCoarsePicard,
    directCoarsePicard_eq_nodalPicard_linOp, nodalPicard, nodalUpdate, directCenteredField, canonicalCoarseField,
    channelMeanOffset, directEulerCurve, eulerMap, add_sub_cancel_left]

/-- The corresponding derivative uses the same finite scalar coefficients. -/
theorem coarsePicardPerturbationDeriv_succ_linOp (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    coarsePicardPerturbationDeriv prior hJ s h (k+1) u z =
      linOp (directCoarseCoeff hJ s h)
        (fun p => canonicalCoarseFieldDeriv prior hJ s h k (directCoarseNode hJ s h p) z) u := by
  rw [coarsePicardPerturbationDeriv, canonicalCoarseJacobian_succ, add_sub_cancel_left]
  rfl

/-- Exact signed-divergence transport through the actual next Picard update. -/
theorem coarsePicardPerturbation_signedTrace_succ (hp : MemLp id 2 prior) (hh : 0 < h)
    (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪z-Channel.posteriorMean prior s z, coarsePicardPerturbation prior hJ s h (k+1) u z⟫ -
      Channel.operatorTrace (coarsePicardPerturbationDeriv prior hJ s h (k+1) u z) =
    linOp (directCoarseCoeff hJ s h)
      (fun p => canonicalCoarseTraceData prior hJ s h k (directCoarseNode hJ s h p) z) u := by
  rw [coarsePicardPerturbation_succ_linOp, coarsePicardPerturbationDeriv_succ_linOp,
    signedTrace_linOp]
  congr 1
  funext p
  exact canonicalCoarseField_signedTrace prior hJ s h hp k _ (directCoarseNode_ne_start hJ s h hh p) z

end SqrtDiffusion.Algorithm.Execution
