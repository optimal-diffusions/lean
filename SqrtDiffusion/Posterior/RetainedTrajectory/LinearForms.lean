import SqrtDiffusion.Predictor.Retained.CoefficientForm
import SqrtDiffusion.Predictor.PartialIntegrationRetained

/-!
# Scalar-coefficient (linear form) representation of the retained scaled coefficient and
auxiliary points (Track B1 of the retained exact-score comparison)

The scaled Chebyshev coefficient `β_g = 𝒱_{ι,r}^{(ρ)} f = C_* J ρ^r g_{ι,r}(f)`
(`eq:scaled-chebyshev-coefficient`, `retainedScaledCoefficient`) and the auxiliary points
`x^{aux}_{ι,r,±} = Z^E(u₊) ± ω_{u₊} β_g` (`retainedAuxPoint`) are finite sums of the nodal data with
**real scalar coefficients independent of the data and of the starting point `z`**
(model: `retainedPicardOp_eq_linOp`).

* `retainedCmpWeight hN s x i r p`: the weight of the datum at node `p = (ι', j)` in the Chebyshev
  coefficient `g_{ι,r}`; defined as coordinate `p` of the coefficient of the unit data.
* `retainedCoefficient_map`, `retainedScaledCoefficient_map`: naturality under continuous linear maps.
* `retainedCoefficient_eq_sum`, `retainedScaledCoefficient_eq_sum`,
  `retainedAuxPoint_eq_euler_add_linForm`: the finite-sum (linear form) representations.
* `retainedCmpScaledForm`: the scaled coefficient as a real-linear map on the nodal data
  (with the pi sup norm `‖f‖_nodes`), and its explicit norm bound at `ρ_J` (log-free).
-/

noncomputable section

open Set

namespace SqrtDiffusion.RetainedComparison

open SqrtDiffusion.Predictor

/-- A scalar-coefficient linear form of nodal data: `Σ_p c_p • v_p`. -/
def retainedCmpLinForm {P W : Type*} [Fintype P] [AddCommGroup W] [Module ℝ W]
    (c : P → ℝ) (v : P → W) : W := ∑ p, c p • v p

theorem retainedCmpLinForm_add {P W : Type*} [Fintype P] [AddCommGroup W] [Module ℝ W]
    (c : P → ℝ) (v w : P → W) :
    retainedCmpLinForm c (v + w) = retainedCmpLinForm c v + retainedCmpLinForm c w := by
  simp [retainedCmpLinForm, smul_add, Finset.sum_add_distrib]

theorem retainedCmpLinForm_sub {P W : Type*} [Fintype P] [AddCommGroup W] [Module ℝ W]
    (c : P → ℝ) (v w : P → W) :
    retainedCmpLinForm c (v - w) = retainedCmpLinForm c v - retainedCmpLinForm c w := by
  simp [retainedCmpLinForm, smul_sub, Finset.sum_sub_distrib]

theorem retainedCmpLinForm_smul {P W : Type*} [Fintype P] [AddCommGroup W] [Module ℝ W]
    (c : P → ℝ) (a : ℝ) (v : P → W) :
    retainedCmpLinForm c (a • v) = a • retainedCmpLinForm c v := by
  simp [retainedCmpLinForm, Finset.smul_sum, smul_comm a]

theorem retainedCmpLinForm_smul_coeff {P W : Type*} [Fintype P] [AddCommGroup W] [Module ℝ W]
    (c : P → ℝ) (a : ℝ) (v : P → W) :
    retainedCmpLinForm (fun p => a * c p) v = a • retainedCmpLinForm c v := by
  simp [retainedCmpLinForm, Finset.smul_sum, mul_smul]

/-- A linear form of the nodal data commutes with every real-linear map applied to the data. -/
theorem retainedCmpLinForm_map {P W W' : Type*} [Fintype P] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] (T : W →ₗ[ℝ] W') (c : P → ℝ) (v : P → W) :
    T (retainedCmpLinForm c v) = retainedCmpLinForm c (fun p => T (v p)) := by
  simp [retainedCmpLinForm, map_sum]

/-- Norm bound of a linear form through the weights. -/
theorem norm_retainedCmpLinForm_le {P W : Type*} [Fintype P] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (c : P → ℝ) (v : P → W) {B : ℝ} (hv : ∀ p, ‖v p‖ ≤ B) :
    ‖retainedCmpLinForm c v‖ ≤ (∑ p, |c p|) * B := by
  unfold retainedCmpLinForm
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hv p) (abs_nonneg _)

section Weights

variable {N M : ℕ}

/-- The real weight of the datum at node `p = (ι', j)` in the Chebyshev coefficient `g_{ι,r}` of the
normalized correction on `I_ι`: coordinate `p` of the coefficient of the unit data `δ_q`
(`q ↦ Pi.single q 1`).  It depends only on `(N, s, x, ι, r)`, not on the data and not on the
starting point. -/
def retainedCmpWeight (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (i : Fin M) (r : Fin (N + 1))
    (p : Fin M × Fin (N + 1)) : ℝ :=
  retainedCoefficient hN s x
    (fun a b => (Pi.single (a, b) (1 : ℝ) : Fin M × Fin (N + 1) → ℝ)) i r p

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂]

/-- **Naturality of the Chebyshev coefficients** `g_{ι,r}` under continuous linear maps. -/
theorem retainedCoefficient_map (T : E₁ →L[ℝ] E₂) (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)
    (v : Fin M → Fin (N + 1) → E₁) (i : Fin M) (r : Fin (N + 1)) :
    retainedCoefficient hN s x (fun a b => T (v a b)) i r = T (retainedCoefficient hN s x v i r) := by
  unfold retainedCoefficient
  rw [retainedNormalizedNodes_map T hN s x v i]
  exact (map_lobattoChebyshevCoefficient (T.toLinearMap) _ r).symm

/-- **Naturality of the scaled coefficient** `𝒱_{ι,r}^{(ρ)}` under continuous linear maps. -/
theorem retainedScaledCoefficient_map (T : E₁ →L[ℝ] E₂) (hN : 0 < N) (s : ℝ)
    (x : Fin (M + 1) → ℝ) (v : Fin M → Fin (N + 1) → E₁) (Cstar ρ : ℝ) (i : Fin M)
    (r : Fin (N + 1)) :
    retainedScaledCoefficient hN s x (fun a b => T (v a b)) Cstar ρ i r =
      T (retainedScaledCoefficient hN s x v Cstar ρ i r) := by
  unfold retainedScaledCoefficient
  rw [retainedCoefficient_map, map_smul]

end Weights

section Real

variable {N M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Chebyshev coefficient is a finite sum with scalar weights**:
`g_{ι,r}(f) = Σ_p w_{ι,r,p} • f_p`, for nodal data in any real normed space. -/
theorem retainedCoefficient_eq_sum (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)
    (v : Fin M → Fin (N + 1) → E) (i : Fin M) (r : Fin (N + 1)) :
    retainedCoefficient hN s x v i r =
      ∑ p : Fin M × Fin (N + 1), retainedCmpWeight hN s x i r p • v p.1 p.2 := by
  classical
  let T : (Fin M × Fin (N + 1) → ℝ) →L[ℝ] E :=
    ∑ p, (ContinuousLinearMap.proj p : (Fin M × Fin (N + 1) → ℝ) →L[ℝ] ℝ).smulRight (v p.1 p.2)
  have hT : ∀ c, T c = ∑ p, c p • v p.1 p.2 := by
    intro c
    simp [T]
  have hδ : ∀ q : Fin M × Fin (N + 1), T (Pi.single q (1 : ℝ)) = v q.1 q.2 := by
    intro q
    rw [hT]
    simp [Pi.single_apply]
  have hv : v = fun a b => T (Pi.single (a, b) (1 : ℝ)) := by
    funext a b; exact (hδ (a, b)).symm
  conv_lhs => rw [hv]
  rw [retainedCoefficient_map T hN s x
    (fun a b => (Pi.single (a, b) (1 : ℝ) : Fin M × Fin (N + 1) → ℝ)) i r, hT]
  rfl

/-- **`eq:scaled-chebyshev-coefficient` as a linear form of the nodal data**:
`β_g = 𝒱_{ι,r}^{(ρ)} f = Σ_p (C_* J ρ^r w_{ι,r,p}) • f_p`, with real weights independent of the data
and of the starting point. -/
theorem retainedScaledCoefficient_eq_sum (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)
    (v : Fin M → Fin (N + 1) → E) (Cstar ρ : ℝ) (i : Fin M) (r : Fin (N + 1)) :
    retainedScaledCoefficient hN s x v Cstar ρ i r =
      ∑ p : Fin M × Fin (N + 1),
        (Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ) * retainedCmpWeight hN s x i r p) •
          v p.1 p.2 := by
  unfold retainedScaledCoefficient
  rw [retainedCoefficient_eq_sum, Finset.smul_sum]
  simp only [mul_smul]

/-- The same as `retainedScaledCoefficient_eq_sum`, with the explicit coefficient family
`retainedCmpScaledWeight = C_* J ρ^r w_{ι,r,p}`. -/
def retainedCmpScaledWeight (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (Cstar ρ : ℝ) (i : Fin M)
    (r : Fin (N + 1)) (p : Fin M × Fin (N + 1)) : ℝ :=
  Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ) * retainedCmpWeight hN s x i r p

theorem retainedScaledCoefficient_eq_linForm (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)
    (v : Fin M → Fin (N + 1) → E) (Cstar ρ : ℝ) (i : Fin M) (r : Fin (N + 1)) :
    retainedScaledCoefficient hN s x v Cstar ρ i r =
      retainedCmpLinForm (retainedCmpScaledWeight hN s x Cstar ρ i r) (fun p => v p.1 p.2) :=
  retainedScaledCoefficient_eq_sum hN s x v Cstar ρ i r

/-- **The auxiliary points are the Euler look-ahead point plus a scalar-coefficient linear form of the
nodal data**: `x^{aux} = z_E + Σ_p (σ ω_{u₊} C_* J ρ^r w_{ι,r,p}) • f_p`. -/
theorem retainedAuxPoint_eq_euler_add_linForm (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)
    (v : Fin M → Fin (N + 1) → E) (Cstar ρ ωp σ : ℝ) (zE : E) (i : Fin M) (r : Fin (N + 1)) :
    retainedAuxPoint hN s x v Cstar ρ ωp σ zE i r =
      zE + retainedCmpLinForm (fun p => σ * ωp * retainedCmpScaledWeight hN s x Cstar ρ i r p)
        (fun p => v p.1 p.2) := by
  unfold retainedAuxPoint
  rw [retainedScaledCoefficient_eq_linForm, retainedCmpLinForm_smul_coeff]

/-- The scaled coefficient as a real-linear map of the nodal data (indexed by `Fin M × Fin (N+1)`). -/
def retainedCmpScaledForm (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (Cstar ρ : ℝ) (i : Fin M)
    (r : Fin (N + 1)) : (Fin M × Fin (N + 1) → E) →ₗ[ℝ] E where
  toFun f := retainedCmpLinForm (retainedCmpScaledWeight hN s x Cstar ρ i r) f
  map_add' f g := retainedCmpLinForm_add _ f g
  map_smul' a f := by simpa using retainedCmpLinForm_smul _ a f

theorem retainedCmpScaledForm_apply (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (Cstar ρ : ℝ)
    (i : Fin M) (r : Fin (N + 1)) (f : Fin M × Fin (N + 1) → E) :
    retainedCmpScaledForm hN s x Cstar ρ i r f =
      retainedScaledCoefficient hN s x (fun a b => f (a, b)) Cstar ρ i r :=
  (retainedScaledCoefficient_eq_linForm hN s x (fun a b => f (a, b)) Cstar ρ i r).symm

variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)

include hm

/-- **Norm of the scaled form at `ρ_J`** (`eq:picard-narrow-operators`, log-free):
`‖𝒱_{ι,r}^{(ρ_J)} f‖ ≤ 8 C_* e^{c_ρ} J ‖f‖_nodes`, for the sup norm over all nodes. -/
theorem norm_retainedCmpScaledForm_rhoJ_le (Cstar cρ : ℝ) (i : Fin M) (r : Fin (N + 1))
    (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (f : Fin M × Fin (N + 1) → E) :
    ‖retainedCmpScaledForm hN s x Cstar (rhoJ cρ (N + 1)) i r f‖ ≤
      (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) * ‖f‖ := by
  have := norm_retainedScaledCoefficient_rhoJ_le_logFree hN hm (fun a b => f (a, b)) i r hC hc
    (B := ‖f‖) (fun k _ => (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun j =>
      norm_le_pi_norm f (k, j))
  simpa [retainedCmpScaledForm_apply, mul_comm, mul_assoc, mul_left_comm] using this

end Real

end SqrtDiffusion.RetainedComparison
