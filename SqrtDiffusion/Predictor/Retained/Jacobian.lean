import SqrtDiffusion.Predictor.Retained.CoefficientForm
import SqrtDiffusion.Predictor.PicardFrobenius

/-!
# The Jacobian recurrence of the retained iterates (`eq:picard-jacobian-update`) and the bound `𝒜_k`

Differentiating the stored retained update with respect to the starting point `z` (the cache is
`m = F_s(z)`, `F = m̂` for the exact-score recurrence): since the scalar coefficients of `𝒰` do not
depend on `z` (`CoefficientForm`), `D_z Z^{[k+1]}_u - I = (v_u - 1) C_s(z) + 𝒰[C_u(Z^{[k]}_u) D_z Z^{[k]}_u - v_u C_s(z)]`,
`v_u = e^{u-s}`, with `𝒰` acting on matrix-valued (operator-valued) nodal data.

**Real interval** (`[s, s+h]`).  The stored retained iteration is `nodalPicard … (linOp retainedCoeff)`, so
the generic Jacobian recurrence `picardJacobian` of `PicardJacobian.lean` is the Jacobian of the stored
iterates (`hasFDerivAt_retainedPicard`).  The operator-norm bound `𝒜_k ≲ hL + κ_Pic` is
`norm_retainedJacobian_sub_one_le`, and the **Frobenius** bound (Hilbert–Schmidt norm on
`EuclideanSpace ℝ d`, using the mixed Frobenius/operator composition bound of `FrobeniusTransport`)
is `retainedJacobian_frobenius_sub_euler_le`.

**Ellipses** (`E_ρ(I_ι)`).  The analytic continuation of the iterate is `retainedCPicard`; its
Jacobian in the starting point is the continuation `retainedCJacobian` of the same recurrence, the
nested operator acting through its complex coefficients `retainedCCoeff`
(`hasFDerivAt_retainedCPicard`).  The matrices are real-linear maps `V →L[ℝ] V` (a complex normed
space through the post-composition by scalars of `V`); the identification of the manuscript's
`D_z Z` (derivative in a *real* starting point `z ∈ ℝ^d`, complex entries) is obtained by restricting
to the real directions, which can only decrease the **operator norm** bounds proved here.
**Only the operator norm is treated on the ellipses** (the Frobenius norm is treated on the real
interval).  On `E_{ρ_J}` the bound follows from the narrow nodal bound for arbitrary data, because the
nodal data of the Jacobian recurrence are the real-node values of the real Jacobian
(`norm_retainedCJacobian_sub_one_le_narrow`).
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

/-! ### Real interval -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ}

/-- The Jacobian of the stored retained iterates in the starting point: the recurrence
`eq:picard-jacobian-update` with the retained operator. -/
def retainedJacobian (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z : E) (F : ℝ → E → E)
    (C : ℝ → E → E →L[ℝ] E) : ℕ → ℝ → E →L[ℝ] E :=
  picardJacobian (retainedPicardNode hN x) (retainedCoeff hN s x) s z F C

/-- **Jacobian recurrence for the stored retained iterates**: `z ↦ Z^{[k]}_u(z)` (with cache
`F_s(z)`) has Fréchet derivative `retainedJacobian`, provided `F_s` has derivative `C_s(z)` at `z`
and `F_{u_p}` has derivative `C_{u_p}(Z^{[k]}_{u_p})` at the iterate at each node. -/
theorem hasFDerivAt_retainedPicard (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z : E)
    (F : ℝ → E → E) (C : ℝ → E → E →L[ℝ] E) (hFs : HasFDerivAt (F s) (C s z) z)
    (hF : ∀ k (p : Fin M × Fin (N + 1)),
      HasFDerivAt (F (retainedPicardNode hN x p))
        (C (retainedPicardNode hN x p)
          (retainedPicard hN s x z (F s z) F k (retainedPicardNode hN x p)))
        (retainedPicard hN s x z (F s z) F k (retainedPicardNode hN x p))) (k : ℕ) (u : ℝ) :
    HasFDerivAt (fun z' => retainedPicard hN s x z' (F s z') F k u)
      (retainedJacobian hN s x z F C k u) z := by
  simp only [retainedPicard_eq_nodalPicard_linOp]
  exact hasFDerivAt_nodalPicard_linOp _ _ s z F C hFs (fun k p => by
    simpa only [retainedPicard_eq_nodalPicard_linOp] using hF k p) k u

/-- The recurrence in the manuscript's form, with the actual nested operator `𝒰 = retainedCorrection`
acting on operator-valued nodal data:
`D_zZ^{[k+1]}_u - I = (v_u - 1) C_s(z) + 𝒰[C_u(Z^{[k]}_u) D_zZ^{[k]}_u - v_u C_s(z)]`. -/
theorem retainedJacobian_succ (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z : E) (F : ℝ → E → E)
    (C : ℝ → E → E →L[ℝ] E) (k : ℕ) (u : ℝ) :
    retainedJacobian hN s x z F C (k + 1) u - 1 =
      (Real.exp (u - s) - 1) • C s z + retainedCorrection hN s x
        (fun i j => (C (retainedNode hN x i j)
          (retainedPicard hN s x z (F s z) F k (retainedNode hN x i j))).comp
            (retainedJacobian hN s x z F C k (retainedNode hN x i j)) -
          Real.exp (retainedNode hN x i j - s) • C s z) u := by
  have h1 : retainedJacobian hN s x z F C (k + 1) u - 1 =
      (Real.exp (u - s) - 1) • C s z + linOp (retainedCoeff hN s x)
        (fun p => (C (retainedPicardNode hN x p)
          (nodalPicard (retainedPicardNode hN x) (linOp (retainedCoeff hN s x)) s z (F s z) F k
            (retainedPicardNode hN x p))).comp
            (picardJacobian (retainedPicardNode hN x) (retainedCoeff hN s x) s z F C k
              (retainedPicardNode hN x p)) -
          Real.exp (retainedPicardNode hN x p - s) • C s z) u := by
    simp only [retainedJacobian, picardJacobian]; abel
  rw [h1, ← retainedPicardOp_eq_linOp]
  simp only [retainedPicard_eq_nodalPicard_linOp]
  rfl

variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)

include hm

/-- The nodal operator bound `‖𝒰 v (u)‖ ≤ Λ B (u - s)` for operator-valued data, in the coefficient
form. -/
theorem retained_linOp_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : Fin M × Fin (N + 1) → W) (B : ℝ) (hB0 : 0 ≤ B) (hv : ∀ p, ‖v p‖ ≤ B) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) :
    ‖linOp (retainedCoeff hN s x) v u‖ ≤ retainedOperatorConstant N h * B * (u - s) := by
  rw [← retainedPicardOp_eq_linOp]
  exact norm_retainedCorrection_le hN hm (fun i j => v (i, j)) (B := B) (fun k =>
    (pi_norm_le_iff_of_nonneg hB0).mpr fun j => hv (k, j)) hu

/-- **Operator-norm Jacobian bound, real interval** (`𝒜_k ≲ hL + κ_Pic`, uniformly in `k`):
`‖D_zZ^{[k]}_u - I‖ ≤ ((e^h - 1) L + Λ h L (1 + e^h)) / (1 - Λ h L)`, `Λ = Λ² e^h` the real nodal
constant (`retainedOperatorConstant`), `κ = Λ h L < 1`, for `L` bounding the covariance in operator
norm at `(s, z)` and at the iterates at the nodes. -/
theorem norm_retainedJacobian_sub_one_le (z : E) (F : ℝ → E → E) (C : ℝ → E → E →L[ℝ] E) {L : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hCs : ‖C s z‖ ≤ L)
    (hC : ∀ k (p : Fin M × Fin (N + 1)),
      ‖C (retainedPicardNode hN x p)
        (retainedPicard hN s x z (F s z) F k (retainedPicardNode hN x p))‖ ≤ L)
    (hκ : retainedOperatorConstant N h * h * L < 1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖retainedJacobian hN s x z F C k u - 1‖ ≤
        ((Real.exp h - 1) * L + retainedOperatorConstant N h * h * L * (1 + Real.exp h)) /
          (1 - retainedOperatorConstant N h * h * L) :=
  norm_picardJacobian_sub_one_le _ _ s h z F C hh (retainedOperatorConstant_nonneg N h) hL
    (retainedPicardNode_mem hN hm)
    (fun v B hB hv u hu => retained_linOp_bound hm v B hB hv hu) hCs
    (fun k p => by simpa only [retainedPicard_eq_nodalPicard_linOp] using hC k p) hκ k

/-- The simplified form `‖D_zZ^{[k]} - I‖ ≤ (8/3) h L + 4 κ`, `κ = Λ h L ≤ 1/4`, `h ≤ 1/2`. -/
theorem norm_retainedJacobian_sub_one_le_simple (z : E) (F : ℝ → E → E)
    (C : ℝ → E → E →L[ℝ] E) {L : ℝ} (hh : 0 ≤ h) (hh2 : h ≤ 1 / 2) (hL : 0 ≤ L)
    (hCs : ‖C s z‖ ≤ L)
    (hC : ∀ k (p : Fin M × Fin (N + 1)),
      ‖C (retainedPicardNode hN x p)
        (retainedPicard hN s x z (F s z) F k (retainedPicardNode hN x p))‖ ≤ L)
    (hκ : retainedOperatorConstant N h * h * L ≤ 1 / 4) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖retainedJacobian hN s x z F C k u - 1‖ ≤
        8 / 3 * h * L + 4 * (retainedOperatorConstant N h * h * L) := by
  intro u hu
  have h1 := norm_retainedJacobian_sub_one_le hm z F C hh hL hCs hC (by linarith) k u hu
  refine h1.trans ?_
  have hΛ := retainedOperatorConstant_nonneg N h
  have hκ0 : 0 ≤ retainedOperatorConstant N h * h * L := by positivity
  have hpos : 0 < 1 - retainedOperatorConstant N h * h * L := by linarith
  have he := exp_le_one_add_two_mul hh hh2
  rw [div_le_iff₀ hpos]
  have hc : (Real.exp h - 1) * L + retainedOperatorConstant N h * h * L * (1 + Real.exp h) ≤
      2 * h * L + 3 * (retainedOperatorConstant N h * h * L) := by
    have : (Real.exp h - 1) * L ≤ 2 * h * L := by gcongr; linarith
    have : retainedOperatorConstant N h * h * L * (1 + Real.exp h) ≤
        retainedOperatorConstant N h * h * L * 3 := by gcongr; linarith
    linarith
  have hhL : 0 ≤ h * L := mul_nonneg hh hL
  nlinarith

/-- **Frobenius-norm Jacobian bound, real interval.**  For the Euclidean state space, the
Hilbert–Schmidt norm of `D_zZ^{[k]}_u` minus the Euler Jacobian `I + (v_u - 1) C_s(z)` is at most
`Λ h L_F (1 + D + e^h)`, `D` the operator-norm deviation bound of
`norm_retainedJacobian_sub_one_le`, `L_F` a Frobenius bound of the covariance (the retained operator has
the same nodal constant `Λ = Λ² e^h` for Frobenius-valued data).  Uniform in `k ≤ K`. -/
theorem retainedJacobian_frobenius_sub_euler_le {d : Type*} [Fintype d] [DecidableEq d]
    (z : EuclideanSpace ℝ d) (F : ℝ → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (C : ℝ → EuclideanSpace ℝ d → EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d) (K : ℕ)
    {Lop LF : ℝ} (hh : 0 ≤ h) (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hCsop : ‖C s z‖ ≤ Lop) (hCsF : Real.sqrt (Posterior.clmFrobeniusSq (C s z)) ≤ LF)
    (hCop : ∀ r < K, ∀ p : Fin M × Fin (N + 1),
      ‖C (retainedPicardNode hN x p)
        (retainedPicard hN s x z (F s z) F r (retainedPicardNode hN x p))‖ ≤ Lop)
    (hCF : ∀ r < K, ∀ p : Fin M × Fin (N + 1),
      Real.sqrt (Posterior.clmFrobeniusSq
        (C (retainedPicardNode hN x p)
          (retainedPicard hN s x z (F s z) F r (retainedPicardNode hN x p)))) ≤ LF)
    (hκ : retainedOperatorConstant N h * h * Lop < 1) (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Icc s (s + h)) :
    Real.sqrt (Posterior.clmFrobeniusSq
      (retainedJacobian hN s x z F C k u - (1 + (Real.exp (u - s) - 1) • C s z))) ≤
      retainedOperatorConstant N h * h * LF *
        (1 + ((Real.exp h - 1) * Lop +
            retainedOperatorConstant N h * h * Lop * (1 + Real.exp h)) /
              (1 - retainedOperatorConstant N h * h * Lop) + Real.exp h) := by
  have hΛ := retainedOperatorConstant_nonneg N h
  refine hs_picardJacobian_sub_euler_le_uniform (retainedPicardNode hN x) (retainedCoeff hN s x)
    s h z F C K hh hΛ hΛ hLop hLF (retainedPicardNode_mem hN hm)
    (fun A B hB hA u hu => retained_linOp_bound hm A B hB hA hu)
    (fun A B hB hA u hu => ?_) hCsop hCsF
    (fun r hr p => by simpa only [retainedPicard_eq_nodalPicard_linOp] using hCop r hr p)
    (fun r hr p => by simpa only [retainedPicard_eq_nodalPicard_linOp] using hCF r hr p)
    hκ k hk u hu
  rw [← norm_clmFlat, clmFlat_linOp, ← retainedPicardOp_eq_linOp]
  exact norm_retainedCorrection_le hN hm (fun i j => clmFlat (A (i, j))) (B := B) (fun k =>
    (pi_norm_le_iff_of_nonneg hB).mpr fun j => by
      rw [norm_clmFlat]; exact hA (k, j)) hu

end Real

end SqrtDiffusion.Predictor
