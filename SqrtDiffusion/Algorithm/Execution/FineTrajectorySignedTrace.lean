import SqrtDiffusion.Algorithm.Execution.FineTrajectoryJeffreys

/-! # Exact signed-trace transport through the fine Picard update (T4 / F3)

Fine analogue of `CanonicalSignedTrace` (coarse).  The next fine correction is the stored scalar
nodal operator applied to the centered field of the previous canonical iterate, so the signed
combination `r_s · Δ - tr D_zΔ` of the next correction is the same operator applied to the nodal
signed combination `r_s · ζ_j - tr D_zζ_j` (`finePicardPerturbation_signedTrace_succ`).  At real nodal
times `t ≠ s` the nodal combination is the explicit right-hand side of the manuscript's
`eq:trace-identity` (`canonicalFineField_signedTrace`); at the starting node `t = s` it vanishes
(`canonicalFineSigned_start`).  Nothing here is a bound: they are exact identities. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h : ℝ)

/-- Genuine derivative in the starting point of the centered field of the `k`-th canonical fine
iterate, `D_zζ_t = C_t(Z^{[k]}_t) D_zZ^{[k]}_t - e^{t-s} C_s`. -/
def canonicalFineFieldDeriv (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Channel.posteriorCovariance prior t (canonicalFinePicard prior hJ s h k t z)).comp
      (canonicalFineJacobian prior hJ s h k t z) -
    Real.exp (t - s) • Channel.posteriorCovariance prior s z

/-- The explicit right-hand side of `eq:trace-identity` along the actual canonical fine iterate. -/
def canonicalFineTraceData (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (t - s) / (Real.exp (t - s) - 1) *
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (canonicalFinePicard prior hJ s h k t z))).toReal +
    (Real.exp (t - s) + 1) / (2 * Real.exp (t - s)) *
      ‖canonicalFineField prior hJ s h k t z‖ ^ 2 -
    Real.exp (t - s) / (Real.exp (t - s) - 1) *
      ⟪finePicardPerturbation prior hJ s h k t z, canonicalFineField prior hJ s h k t z⟫ -
    (Real.exp (t - s) - 1) / (2 * Real.exp (t - s)) *
      (Channel.operatorTrace (Channel.posteriorCovariance prior t
          (canonicalFinePicard prior hJ s h k t z)) +
        Real.exp (t - s) ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior s z)) -
    Channel.operatorTrace ((Channel.posteriorCovariance prior t
      (canonicalFinePicard prior hJ s h k t z)).comp
        (canonicalFineJacobian prior hJ s h k t z - ContinuousLinearMap.id ℝ _))

/-- The nodal signed combination `r_s · ζ - tr D_zζ` of the centered field of the `k`-th iterate. -/
def canonicalFineSigned (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  ⟪z - Channel.posteriorMean prior s z, canonicalFineField prior hJ s h k t z⟫ -
    Channel.operatorTrace (canonicalFineFieldDeriv prior hJ s h k t z)

theorem hasFDerivAt_canonicalFineField (hp : MemLp id 2 prior)
    (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (canonicalFineField prior hJ s h k t)
      (canonicalFineFieldDeriv prior hJ s h k t z) z :=
  hasFDerivAt_channelMeanOffset prior hp s t
    (hasFDerivAt_canonicalFinePicard prior hJ s h hp k t z)

/-- **`eq:trace-identity` for the actual fine iterates**, at any real time `t ≠ s`. -/
theorem canonicalFineField_signedTrace (hp : MemLp id 2 prior)
    (k : ℕ) (t : ℝ) (ht : t ≠ s) (z : EuclideanSpace ℝ ι) :
    canonicalFineSigned prior hJ s h k t z = canonicalFineTraceData prior hJ s h k t z := by
  have ht' := trace_identity prior hp s t ht (canonicalFinePicard prior hJ s h k t) z
    (hasFDerivAt_canonicalFinePicard prior hJ s h hp k t z).differentiableAt
  rw [(hasFDerivAt_canonicalFinePicard prior hJ s h hp k t z).fderiv] at ht'
  have hd := (hasFDerivAt_canonicalFineField prior hJ s h hp k t z).fderiv
  change fderiv ℝ (channelMeanOffset prior s t (canonicalFinePicard prior hJ s h k t)) z = _ at hd
  rw [hd] at ht'
  have hdisp : channelPosteriorPairDisplacement prior s t z
      (canonicalFinePicard prior hJ s h k t z) =
      finePicardPerturbation prior hJ s h k t z := by
    unfold channelPosteriorPairDisplacement finePicardPerturbation eulerMap
    abel
  rw [hdisp] at ht'
  exact ht'

/-- Finite scalar integration commutes with the signed divergence combination. -/
theorem fine_signedTrace_linOp {P : Type*} [Fintype P] (coeff : P → ℝ → ℝ)
    (f : P → EuclideanSpace ℝ ι)
    (D : P → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (r : EuclideanSpace ℝ ι) (u : ℝ) :
    ⟪r, linOp coeff f u⟫ - Channel.operatorTrace (linOp coeff D u) =
      linOp coeff (fun p => ⟪r, f p⟫ - Channel.operatorTrace (D p)) u := by
  simp only [linOp, inner_sum, inner_smul_right, map_sum, map_smul, smul_eq_mul,
    ← Finset.sum_sub_distrib, mul_sub]

/-- The next fine correction is the scalar nodal operator applied to the old centered field. -/
theorem finePicardPerturbation_succ_linOp (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    finePicardPerturbation prior hJ s h (k + 1) u z =
      linOp (directFineCoeff hJ s h)
        (fun j => canonicalFineField prior hJ s h k (directFineNode hJ s h j) z) u := by
  simp only [finePicardPerturbation, canonicalFinePicard,
    directFinePicard_eq_nodalPicard_linOp, nodalPicard, nodalUpdate, directCenteredField,
    canonicalFineField, channelMeanOffset, directEulerCurve, eulerMap, add_sub_cancel_left]

/-- The corresponding derivative uses the same scalar coefficients. -/
theorem finePicardPerturbationDeriv_succ_linOp (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    finePicardPerturbationDeriv prior hJ s h (k + 1) u z =
      linOp (directFineCoeff hJ s h)
        (fun j => canonicalFineFieldDeriv prior hJ s h k (directFineNode hJ s h j) z) u := by
  rw [finePicardPerturbationDeriv, canonicalFineJacobian_succ, add_sub_cancel_left]
  rfl

/-- **Exact signed-trace transport through the next fine update.** -/
theorem finePicardPerturbation_signedTrace_succ (k : ℕ) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪z - Channel.posteriorMean prior s z, finePicardPerturbation prior hJ s h (k + 1) u z⟫ -
      Channel.operatorTrace (finePicardPerturbationDeriv prior hJ s h (k + 1) u z) =
    linOp (directFineCoeff hJ s h)
      (fun j => canonicalFineSigned prior hJ s h k (directFineNode hJ s h j) z) u := by
  rw [finePicardPerturbation_succ_linOp, finePicardPerturbationDeriv_succ_linOp,
    fine_signedTrace_linOp]
  rfl

/-- The scalar nodal operator of the fine step vanishes at the starting time. -/
theorem linOp_directFineCoeff_self {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : Fin J → W) :
    linOp (directFineCoeff hJ s h) v s = 0 := by
  rw [← directFineOp_eq_linOp]
  exact directFineNodalIntegral_self hJ s h v

/-- At the starting time every canonical fine iterate is the starting point. -/
theorem canonicalFinePicard_start (k : ℕ) (z : EuclideanSpace ℝ ι) :
    canonicalFinePicard prior hJ s h k s z = z := by
  cases k with
  | zero => simp [canonicalFinePicard_zero, eulerMap]
  | succ k =>
    have := finePicardPerturbation_succ_linOp prior hJ s h k s z
    rw [linOp_directFineCoeff_self] at this
    have h2 := canonicalFinePicard_eq_euler_add prior hJ s h (k + 1) s z
    rw [this] at h2
    simpa [eulerMap] using h2

/-- The Euler Jacobian at the starting time is the identity. -/
theorem eulerJacobian_start (z : EuclideanSpace ℝ ι) :
    eulerJacobian prior s (s - s) z = ContinuousLinearMap.id ℝ _ := by
  unfold eulerJacobian
  simp only [sub_self, Real.exp_zero]
  ext v
  simp

/-- At the starting time every canonical fine Jacobian is the identity. -/
theorem canonicalFineJacobian_start (k : ℕ) (z : EuclideanSpace ℝ ι) :
    canonicalFineJacobian prior hJ s h k s z = ContinuousLinearMap.id ℝ _ := by
  cases k with
  | zero => rw [canonicalFineJacobian_zero, eulerJacobian_start]
  | succ k =>
    rw [canonicalFineJacobian_succ, linOp_directFineCoeff_self, eulerJacobian_start, add_zero]

/-- The nodal signed combination vanishes at the starting node `t = s`. -/
theorem canonicalFineSigned_start (k : ℕ) (z : EuclideanSpace ℝ ι) :
    canonicalFineSigned prior hJ s h k s z = 0 := by
  unfold canonicalFineSigned canonicalFineField canonicalFineFieldDeriv channelMeanOffset
  rw [canonicalFinePicard_start, canonicalFineJacobian_start]
  simp

end SqrtDiffusion.Algorithm.Execution
