import SqrtDiffusion.Posterior.RetainedTrajectory.Iterates
import SqrtDiffusion.Predictor.FrobeniusTransport
import SqrtDiffusion.Predictor.PicardFrobenius
import SqrtDiffusion.Predictor.DirectTwoStartPicard

/-!
# Log-free nodal operator and Jacobian bounds for the retained exact-score iterates (Track B2)

The log-free partial integration of `PartialIntegrationRetained` gives the real nodal bound
`‖(𝒰 f)(u)‖ ≤ Λ_lf ‖f‖_nodes (u − s)` with `Λ_lf = 4 Λ_N e^h` (`Λ_N = retainedLebesgue N = 4 + 2 H_N`,
a single Lebesgue factor; `retainedOperatorConstant` has `Λ_N² e^h`).  This module

* packages it as a `NodalOperator` (`retainedCmpNodalOperator`), so that the generic two-starting-point
  finite stability (`norm_picard_pair_sub_le_finite`) applies with `Λ = Λ_lf`;
* proves the operator-norm and Frobenius-norm Jacobian bounds of the retained iterates with `Λ_lf`
  (`retainedCmp_jacobian_sub_one_le_logFree`, `retainedCmp_jacobian_frobenius_sub_euler_le_logFree`);
* bounds the nodal field derivatives `D_zζ = C D_zZ − v C_s` in operator and Frobenius norm
  (`retainedCmpFieldDeriv_norm_le`, `retainedCmpFieldDeriv_frobenius_le`).
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace SqrtDiffusion.RetainedComparison

open SqrtDiffusion.Predictor SqrtDiffusion.Posterior

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ}
variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)

include hm

/-- The retained scheme as a generic nodal Picard scheme with the **log-free** constant
`Λ_lf = 4 Λ_N e^h` (`norm_retainedCorrection_le_logFree`). -/
def retainedCmpNodalOperator :
    NodalOperator (Fin M × Fin (N + 1)) E s h (retainedOperatorConstantLogFree N h) where
  node := retainedPicardNode hN x
  op := retainedPicardOp hN s x
  node_mem := retainedPicardNode_mem hN hm
  op_sub v w u := retainedCorrection_sub hN s x (fun i j => v (i, j)) (fun i j => w (i, j)) u
  op_continuous _ := continuous_retainedCorrection (hN := hN) _
  lam_nonneg := retainedOperatorConstantLogFree_nonneg N h
  op_bound v _ hB hv _ hu :=
    norm_retainedCorrection_le_logFree hN hm (fun i j => v (i, j)) (fun k =>
      (pi_norm_le_iff_of_nonneg hB).mpr fun j => hv (k, j)) hu

theorem retainedCmpNodalOperator_picard (z m : E) (F : ℝ → E → E) :
    (retainedCmpNodalOperator (hN := hN) hm).picard z m F = retainedPicard hN s x z m F := rfl

/-- The log-free nodal bound in the coefficient form `linOp (retainedCoeff …)`, for data in any real
normed space (e.g. operator-valued). -/
theorem retainedCmp_linOp_bound_logFree {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : Fin M × Fin (N + 1) → W) (B : ℝ) (hB0 : 0 ≤ B) (hv : ∀ p, ‖v p‖ ≤ B) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) :
    ‖linOp (retainedCoeff hN s x) v u‖ ≤ retainedOperatorConstantLogFree N h * B * (u - s) := by
  rw [← retainedPicardOp_eq_linOp]
  exact norm_retainedCorrection_le_logFree hN hm (fun i j => v (i, j)) (B := B) (fun k =>
    (pi_norm_le_iff_of_nonneg hB0).mpr fun j => hv (k, j)) hu

/-- **Operator-norm Jacobian bound, log-free** (`𝒜_k ≲ hL + κ_Pic`): with `Λ = Λ_lf = 4 Λ_N e^h`,
`κ = Λ h L < 1`,
`‖D_zZ^{[k]}_u − I‖ ≤ ((e^h − 1) L + Λ h L (1 + e^h)) / (1 − Λ h L)`. -/
theorem retainedCmp_jacobian_sub_one_le_logFree (z : E) (F : ℝ → E → E)
    (C : ℝ → E → E →L[ℝ] E) {L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hCs : ‖C s z‖ ≤ L)
    (hC : ∀ k (p : Fin M × Fin (N + 1)),
      ‖C (retainedPicardNode hN x p)
        (retainedPicard hN s x z (F s z) F k (retainedPicardNode hN x p))‖ ≤ L)
    (hκ : retainedOperatorConstantLogFree N h * h * L < 1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖retainedJacobian hN s x z F C k u - 1‖ ≤
        ((Real.exp h - 1) * L + retainedOperatorConstantLogFree N h * h * L * (1 + Real.exp h)) /
          (1 - retainedOperatorConstantLogFree N h * h * L) :=
  norm_picardJacobian_sub_one_le _ _ s h z F C hh (retainedOperatorConstantLogFree_nonneg N h) hL
    (retainedPicardNode_mem hN hm)
    (fun v B hB hv u hu => retainedCmp_linOp_bound_logFree hm v B hB hv hu) hCs
    (fun k p => by simpa only [retainedPicard_eq_nodalPicard_linOp] using hC k p) hκ k

end Generic

section Frobenius

variable {d : Type*} [Fintype d] [DecidableEq d] {N M : ℕ}
variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)

include hm

/-- **Frobenius-norm Jacobian bound, log-free.**  The Hilbert–Schmidt norm of
`D_zZ^{[k]}_u − (I + (v_u − 1) C_s)` is at most `Λ_lf h L_F (1 + D + e^h)`, with `D` the operator-norm
deviation bound of `retainedCmp_jacobian_sub_one_le_logFree`.  (Same statement as
`retainedJacobian_frobenius_sub_euler_le` with `Λ_N² e^h` replaced by `4 Λ_N e^h`.) -/
theorem retainedCmp_jacobian_frobenius_sub_euler_le_logFree
    (z : EuclideanSpace ℝ d) (F : ℝ → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (C : ℝ → EuclideanSpace ℝ d → EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d) (K : ℕ)
    {Lop LF : ℝ} (hh : 0 ≤ h) (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hCsop : ‖C s z‖ ≤ Lop) (hCsF : Real.sqrt (clmFrobeniusSq (C s z)) ≤ LF)
    (hCop : ∀ r < K, ∀ p : Fin M × Fin (N + 1),
      ‖C (retainedPicardNode hN x p)
        (retainedPicard hN s x z (F s z) F r (retainedPicardNode hN x p))‖ ≤ Lop)
    (hCF : ∀ r < K, ∀ p : Fin M × Fin (N + 1),
      Real.sqrt (clmFrobeniusSq
        (C (retainedPicardNode hN x p)
          (retainedPicard hN s x z (F s z) F r (retainedPicardNode hN x p)))) ≤ LF)
    (hκ : retainedOperatorConstantLogFree N h * h * Lop < 1) (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Icc s (s + h)) :
    Real.sqrt (clmFrobeniusSq
      (retainedJacobian hN s x z F C k u - (1 + (Real.exp (u - s) - 1) • C s z))) ≤
      retainedOperatorConstantLogFree N h * h * LF *
        (1 + ((Real.exp h - 1) * Lop +
            retainedOperatorConstantLogFree N h * h * Lop * (1 + Real.exp h)) /
              (1 - retainedOperatorConstantLogFree N h * h * Lop) + Real.exp h) := by
  have hΛ := retainedOperatorConstantLogFree_nonneg N h
  refine hs_picardJacobian_sub_euler_le_uniform (retainedPicardNode hN x) (retainedCoeff hN s x)
    s h z F C K hh hΛ hΛ hLop hLF (retainedPicardNode_mem hN hm)
    (fun A B hB hA u hu => retainedCmp_linOp_bound_logFree hm A B hB hA hu)
    (fun A B hB hA u hu => ?_) hCsop hCsF
    (fun r hr p => by simpa only [retainedPicard_eq_nodalPicard_linOp] using hCop r hr p)
    (fun r hr p => by simpa only [retainedPicard_eq_nodalPicard_linOp] using hCF r hr p)
    hκ k hk u hu
  rw [← norm_clmFlat, clmFlat_linOp, ← retainedPicardOp_eq_linOp]
  exact norm_retainedCorrection_le_logFree hN hm (fun i j => clmFlat (A (i, j))) (B := B) (fun k =>
    (pi_norm_le_iff_of_nonneg hB).mpr fun j => by
      rw [norm_clmFlat]; exact hA (k, j)) hu

end Frobenius

section FieldDeriv

variable {ι : Type*} [Fintype ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)

/-- **Operator norm of the nodal field derivative** `D_zζ = C_u(Z_u) D_zZ_u − e^{u−s} C_s`:
`‖D_zζ‖ ≤ L_u (1 + D) + e^{u−s} L_s`, for `‖C_u(Z_u^{[k]})‖ ≤ L_u`, `‖C_s(z)‖ ≤ L_s`,
`‖D_zZ_u^{[k]} − I‖ ≤ D`. -/
theorem retainedCmpFieldDeriv_norm_le (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) {Lt Ls D : ℝ}
    (hCt : ‖Channel.posteriorCovariance prior t (retainedCmpPicard prior hN s x k t z)‖ ≤ Lt)
    (hCs : ‖Channel.posteriorCovariance prior s z‖ ≤ Ls)
    (hJ : ‖retainedCmpJacobian prior hN s x k t z - 1‖ ≤ D) :
    ‖retainedCmpFieldDeriv prior hN s x k t z‖ ≤ Lt * (1 + D) + Real.exp (t - s) * Ls := by
  have hJ' : ‖retainedCmpJacobian prior hN s x k t z‖ ≤ 1 + D := by
    calc _ = ‖(retainedCmpJacobian prior hN s x k t z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖retainedCmpJacobian prior hN s x k t z - 1‖ +
          ‖(1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ := norm_add_le _ _
      _ ≤ D + 1 := add_le_add hJ ContinuousLinearMap.norm_id_le
      _ = 1 + D := by ring
  unfold retainedCmpFieldDeriv
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hJ
  have hLt0 : 0 ≤ Lt := (norm_nonneg _).trans hCt
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hCt hJ' (norm_nonneg _) hLt0)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hCs (Real.exp_pos _).le

variable [DecidableEq ι]

/-- **Frobenius norm of the nodal field derivative** (mixed Frobenius/operator composition bound,
dimension-free): `|D_zζ|_F ≤ L_F (1 + D) + e^{u−s} L_F'`, for `|C_u(Z_u^{[k]})|_F ≤ L_F`,
`|C_s(z)|_F ≤ L_F'`, `‖D_zZ_u^{[k]} − I‖ ≤ D`. -/
theorem retainedCmpFieldDeriv_frobenius_le (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι)
    {LF LF' D : ℝ}
    (hCt : Real.sqrt (clmFrobeniusSq
      (Channel.posteriorCovariance prior t (retainedCmpPicard prior hN s x k t z))) ≤ LF)
    (hCs : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s z)) ≤ LF')
    (hJ : ‖retainedCmpJacobian prior hN s x k t z - 1‖ ≤ D) :
    Real.sqrt (clmFrobeniusSq (retainedCmpFieldDeriv prior hN s x k t z)) ≤
      LF * (1 + D) + Real.exp (t - s) * LF' := by
  have hJ' : ‖retainedCmpJacobian prior hN s x k t z‖ ≤ 1 + D := by
    calc _ = ‖(retainedCmpJacobian prior hN s x k t z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖retainedCmpJacobian prior hN s x k t z - 1‖ +
          ‖(1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ := norm_add_le _ _
      _ ≤ D + 1 := add_le_add hJ ContinuousLinearMap.norm_id_le
      _ = 1 + D := by ring
  have hLF : 0 ≤ LF := (Real.sqrt_nonneg _).trans hCt
  unfold retainedCmpFieldDeriv
  refine (sqrt_clmFrobeniusSq_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (sqrt_clmFrobeniusSq_comp_le _ _).trans (mul_le_mul hCt hJ' (norm_nonneg _) hLF)
  · rw [sqrt_clmFrobeniusSq_smul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hCs (Real.exp_pos _).le

end FieldDeriv

end SqrtDiffusion.RetainedComparison
