import SqrtDiffusion.Predictor.Retained.ComplexContraction
import SqrtDiffusion.Predictor.PicardJacobian

/-!
# Coefficient form of the retained operator

The retained correction `𝒰` is a finite sum of nodal data with *scalar* coefficients independent of
the data, and of the starting point `z` (the scalar coefficients of `𝒰` depend only on the mesh and on
`s`).  This is the structural fact behind "differentiation in `z` commutes with `𝒰`", the first step of
the Jacobian recurrence `eq:picard-jacobian-update`.

* **Naturality.** `𝒰` commutes with every continuous linear map `T` applied to the nodal data:
  `𝒰 (T ∘ v) = T (𝒰 v)` (`retainedCorrection_map`), and the complex extension commutes with every
  `ℂ`-linear map (`retainedCPiece_map`).
* **Coefficients.** Apply naturality to `T c = Σ_p c_p v_p` and the data `δ_p` (the unit vectors): the
  coefficient of the datum at node `p` is the correction of `δ_p` evaluated in coordinate `p`
  (`retainedCoeff`, real; `retainedCCoeff`, complex).  Consequently the stored operator is
  `linOp (retainedCoeff …)` (`retainedPicardOp_eq_linOp`), the complex extension is
  `Σ_p retainedCCoeff p w • v p` (`retainedCPiece_eq_sum`), and the stored iteration is an instance of
  `nodalPicard … (linOp coeff)`, to which the Jacobian machinery of `PicardJacobian.lean` applies.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

/-! ### Naturality under continuous linear maps -/

section Natural

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {N M : ℕ} (T : E₁ →L[ℝ] E₂)

theorem retained_lobattoInterpolate_map (hJ : 2 ≤ N + 1) (a b : ℝ) (v : Fin (N + 1) → E₁) (u : ℝ) :
    lobattoInterpolate hJ a b (fun j => T (v j)) u = T (lobattoInterpolate hJ a b v u) := by
  simp [lobattoInterpolate, vectorInterpolate, map_sum, map_smul]

theorem retained_integratedLobatto_map (hJ : 2 ≤ N + 1) (a b : ℝ) (v : Fin (N + 1) → E₁) (u : ℝ) :
    integratedLobatto hJ a b (fun j => T (v j)) u = T (integratedLobatto hJ a b v u) := by
  simp [integratedLobatto, map_sum, map_smul]

theorem retained_piecewisePrimitive_map (y : Fin (M + 1) → ℝ) (A : Fin M → ℝ → E₁) (u : ℝ) :
    piecewisePrimitive y (fun i t => T (A i t)) u = T (piecewisePrimitive y A u) := by
  simp [piecewisePrimitive, map_sum, map_sub]

variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (v : Fin M → Fin (N + 1) → E₁)

theorem retainedInnerIntegral_map (u : ℝ) :
    retainedInnerIntegral hN x (fun i j => T (v i j)) u = T (retainedInnerIntegral hN x v u) := by
  unfold retainedInnerIntegral
  rw [← retained_piecewisePrimitive_map]
  congr 1
  funext i t
  exact retained_integratedLobatto_map T _ _ _ _ _

theorem retainedNormalizedNodes_map (i : Fin M) :
    retainedNormalizedNodes hN s x (fun i j => T (v i j)) i =
      fun j => T (retainedNormalizedNodes hN s x v i j) := by
  funext j
  simp [retainedNormalizedNodes, retainedInnerIntegral_map, map_smul]

theorem retainedPiece_map (i : Fin M) (u : ℝ) :
    retainedPiece hN s x (fun i j => T (v i j)) i u = T (retainedPiece hN s x v i u) := by
  simp only [retainedPiece, retainedNormalizedNodes_map, retained_lobattoInterpolate_map, map_smul]

/-- **Naturality of the retained correction**: `𝒰 (T ∘ v) = T (𝒰 v)` for every continuous linear
map `T`. -/
theorem retainedCorrection_map (u : ℝ) :
    retainedCorrection hN s x (fun i j => T (v i j)) u = T (retainedCorrection hN s x v u) := by
  unfold retainedCorrection
  rw [← retained_piecewisePrimitive_map]
  congr 1
  funext i t
  exact retainedPiece_map T hN s x v i t

end Natural

/-! ### The real coefficients -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ}

/-- The scalar coefficient of the nodal datum `p = (ι, j)` in the retained correction: the value at `u`
of the correction of the unit data `δ_p`, in coordinate `p`.  It depends only on the mesh and on `s`,
not on the data and not on the starting point. -/
def retainedCoeff (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (p : Fin M × Fin (N + 1)) (u : ℝ) : ℝ :=
  retainedCorrection hN s x
    (fun i j => (Pi.single (i, j) (1 : ℝ) : Fin M × Fin (N + 1) → ℝ)) u p

/-- **The retained operator is `linOp` of its coefficients**: for all nodal data `w` valued in any real
normed space, `𝒰 w (u) = Σ_p retainedCoeff p u • w p`. -/
theorem retainedPicardOp_eq_linOp (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)
    (w : Fin M × Fin (N + 1) → E) (u : ℝ) :
    retainedPicardOp hN s x w u = linOp (retainedCoeff hN s x) w u := by
  classical
  let T : (Fin M × Fin (N + 1) → ℝ) →L[ℝ] E :=
    ∑ p, (ContinuousLinearMap.proj p : (Fin M × Fin (N + 1) → ℝ) →L[ℝ] ℝ).smulRight (w p)
  have hT : ∀ c, T c = ∑ p, c p • w p := by
    intro c
    simp [T]
  have hδ : ∀ q : Fin M × Fin (N + 1), T (Pi.single q (1 : ℝ)) = w q := by
    intro q
    rw [hT]
    simp [Pi.single_apply]
  unfold retainedPicardOp
  have : (fun i j => w (i, j)) = fun i j => T (Pi.single (i, j) (1 : ℝ)) := by
    funext i j; exact (hδ (i, j)).symm
  rw [this, retainedCorrection_map T hN s x
    (fun i j => (Pi.single (i, j) (1 : ℝ) : Fin M × Fin (N + 1) → ℝ)) u, hT]
  rfl

/-- The stored retained iteration is the nodal Picard scheme with the scalar-coefficient operator
`linOp (retainedCoeff …)`. -/
theorem retainedPicard_eq_nodalPicard_linOp (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z m : E)
    (F : ℝ → E → E) (k : ℕ) :
    retainedPicard hN s x z m F k =
      nodalPicard (retainedPicardNode hN x) (linOp (retainedCoeff hN s x)) s z m F k := by
  unfold retainedPicard
  congr 1
  funext w u
  exact retainedPicardOp_eq_linOp hN s x w u

end Real

/-! ### The complex coefficients -/

section Complex

variable {V V₁ V₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V₁]
  [NormedSpace ℂ V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] {N M : ℕ}

theorem retainedC_lobattoInterpolateC_map (a b : ℝ) (T : V₁ →L[ℂ] V₂) (g : Fin (N + 1) → V₁) (w : ℂ) :
    lobattoInterpolateC N a b (fun j => T (g j)) w = T (lobattoInterpolateC N a b g w) := by
  have hc : lobattoChebyshevCoefficient N (fun j => T (g j)) =
      fun r => T (lobattoChebyshevCoefficient N g r) := by
    funext r
    exact (map_lobattoChebyshevCoefficient (T.toLinearMap.restrictScalars ℝ) g r).symm
  unfold lobattoInterpolateC chebyshevReconstructC
  rw [hc]
  simp [map_sum, map_smul]

/-- **Naturality of the complex extension** under `ℂ`-linear continuous maps. -/
theorem retainedCPiece_map (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (T : V₁ →L[ℂ] V₂)
    (v : Fin M → Fin (N + 1) → V₁) (i : Fin M) (w : ℂ) :
    retainedCPiece hN s x (fun j p => T (v j p)) i w = T (retainedCPiece hN s x v i w) := by
  have hT : retainedNormalizedNodes hN s x (fun j p => T (v j p)) i =
      fun j => T (retainedNormalizedNodes hN s x v i j) :=
    retainedNormalizedNodes_map (T.restrictScalars ℝ) hN s x v i
  unfold retainedCPiece
  rw [hT, retainedC_lobattoInterpolateC_map, map_smul]

/-- The complex scalar coefficient of the nodal datum `p` in the complex extension on `I_ι`. -/
def retainedCCoeff (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (i : Fin M)
    (p : Fin M × Fin (N + 1)) (w : ℂ) : ℂ :=
  retainedCPiece hN s x
    (fun j q => (Pi.single (j, q) (1 : ℂ) : Fin M × Fin (N + 1) → ℂ)) i w p

/-- **The complex extension is a finite sum with scalar coefficients**:
`(𝒰 v)_ι(w) = Σ_p retainedCCoeff p w • v p`, for nodal data in any complex normed space. -/
theorem retainedCPiece_eq_sum (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)
    (v : Fin M → Fin (N + 1) → V) (i : Fin M) (w : ℂ) :
    retainedCPiece hN s x v i w = ∑ p, retainedCCoeff hN s x i p w • v p.1 p.2 := by
  classical
  let T : (Fin M × Fin (N + 1) → ℂ) →L[ℂ] V :=
    ∑ p, (ContinuousLinearMap.proj p : (Fin M × Fin (N + 1) → ℂ) →L[ℂ] ℂ).smulRight (v p.1 p.2)
  have hT : ∀ c, T c = ∑ p, c p • v p.1 p.2 := by
    intro c
    simp [T]
  have hδ : ∀ q : Fin M × Fin (N + 1), T (Pi.single q (1 : ℂ)) = v q.1 q.2 := by
    intro q
    rw [hT]
    simp [Pi.single_apply]
  have : v = fun j q => T (Pi.single (j, q) (1 : ℂ)) := by
    funext j q; exact (hδ (j, q)).symm
  conv_lhs => rw [this]
  rw [retainedCPiece_map hN s x T _ i w, hT]
  rfl

end Complex

end SqrtDiffusion.Predictor
