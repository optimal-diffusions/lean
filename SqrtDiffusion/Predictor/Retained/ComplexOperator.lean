import SqrtDiffusion.Predictor.Retained.ComplexGeometry
import SqrtDiffusion.Predictor.Retained.Bounds
import SqrtDiffusion.Predictor.ChebyshevDerivativeEllipse
import SqrtDiffusion.Predictor.AnalyticInterpolationError

/-!
# Complex extension of the retained nested operator `𝒰` to the ellipses `E_ρ(I_ι)`

The retained correction on the subinterval `I_ι` is `u ↦ ω_u ℐ_{J,I_ι}[g](u)` with
`g(u') = ω_{u'}^{-1} ∫_{x_0}^{u'} ℐ_J f` (`eq:picard-correction-map`).  Its analytic continuation
to `z ∈ ℂ` has three ingredients, all polynomial or entire except the division by `ω`:

* the inner integral `G_ι(z) = (∫_{x_0}^{x_ι} ℐ_J f) + ∫_{x_ι}^{z} ℐ_{J,I_ι} f` (the real prefix plus
  the polynomial primitive of the Chebyshev expansion of the interpolant, path independent),
  `retainedCInnerIntegral`;
* the normalized integral `g̃_ι = G_ι/ω`, analytic off the zeros of `ω_z = sinh(z - s)`,
  `retainedCNormalized`;
* the outer interpolation: the polynomial `ℐ_{J,I_ι}[g]` determined by the *real* nodal values of `g`
  (`lobattoInterpolateC`), times `ω_z`: `retainedCPiece`.

`retainedCPiece` is the object that is analytically continued: it is defined for arbitrary nodal data
(no analyticity needed), agrees with the real stored operator on `I_ι`
(`retainedCPiece_eq_retainedCorrection`), and satisfies `retainedC_normalizedNodes_eq`: its real nodal
values are the values of the analytic function `g̃_ι` at the real nodes (this is where analyticity of
the data enters the bounds of `ComplexAnalytic`).

`V` is a complex normed space; its real structure is `NormedSpace.complexToReal`, so the real
operator of `Operator.lean` applies to the same data.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N M : ℕ}
  (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (v : Fin M → Fin (N + 1) → V)

/-- The complex extension of the inner integral on the subinterval `I_ι`:
`G_ι(z) = ∫_{x_0}^{x_ι} ℐ_J f + ∫_{x_ι}^{z} ℐ_{J,I_ι} f`, the second integral being the polynomial
primitive of the Chebyshev expansion of the interpolant on `I_ι`. -/
def retainedCInnerIntegral (i : Fin M) (z : ℂ) : V :=
  retainedInnerIntegral hN x v (x i.castSucc) +
    integratedChebyshevC (x i.castSucc) (x i.succ) (lobattoChebyshevCoefficient N (v i)) z

/-- The normalized integral `g̃_ι(z) = G_ι(z) / ω_z`, `ω_z = sinh(z - s)`; it is analytic where
`ω_z ≠ 0`, in particular on a neighbourhood of every ellipse `E_ρ(I_ι)` of the retained mesh
(`ComplexGeometry`). -/
def retainedCNormalized (i : Fin M) (z : ℂ) : V :=
  (Complex.sinh (z - (s : ℂ)))⁻¹ • retainedCInnerIntegral hN x v i z

/-- **Complex extension of the retained correction on `I_ι`**:
`z ↦ ω_z ℐ_{J,I_ι}[g](z)`, with `ℐ_{J,I_ι}[g]` the polynomial (`lobattoInterpolateC`) through the real
nodal values `g(u_{ι,j})` of the normalized integral. -/
def retainedCPiece (i : Fin M) (z : ℂ) : V :=
  Complex.sinh (z - (s : ℂ)) • lobattoInterpolateC N (x i.castSucc) (x i.succ)
    (retainedNormalizedNodes hN s x v i) z

end Defs

/-- The nodal data of a family of analytic functions `f_j : ℂ → V`, one per subinterval:
`v j k = f_j(u_{j,k})` (the real Lobatto nodes of `I_j`, viewed in `ℂ`). A *family* is used because
neighbouring ellipses overlap and the manuscript's `f` is continued from each `I_j` separately. -/
def retainedCNodalData {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N M : ℕ} (hN : 0 < N)
    (x : Fin (M + 1) → ℝ) (f : Fin M → ℂ → V) : Fin M → Fin (N + 1) → V :=
  fun j => lobattoNodalData hN (x j.castSucc) (x j.succ) (f j)

section Basic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N M : ℕ}
  {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (v : Fin M → Fin (N + 1) → V)

include hm

/-- On the real subinterval `I_ι` the complex inner integral is the real one. -/
theorem retainedCInnerIntegral_ofReal (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedCInnerIntegral hN x v i (u : ℂ) = retainedInnerIntegral hN x v u := by
  have hab := retainedMesh_lt hm i
  have hleft : retainedInnerIntegral hN x v (x i.castSucc) =
      primitivePrefix x
        (fun k => integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)) i := by
    rw [retainedInnerIntegral_on_panel hm v i ⟨le_rfl, hab.le⟩, integratedLobatto_self, add_zero]
  rw [retainedCInnerIntegral, integratedChebyshevC_ofReal, retainedInnerIntegral_on_panel hm v i hu,
    hleft, ← integratedLobatto_eq_integratedChebyshev hN hab]

/-- At the real nodes, the analytic function `g̃_ι` has the nodal values of the normalized
integral: `g̃_ι(u_{ι,j}) = g(u_{ι,j})`. -/
theorem retainedC_normalizedNodes_eq (i : Fin M) :
    retainedNormalizedNodes hN s x v i =
      lobattoNodalData hN (x i.castSucc) (x i.succ) (retainedCNormalized hN s x v i) := by
  funext j
  have hu : retainedNode hN x i j ∈ Icc (x i.castSucc) (x i.succ) := retainedNode_mem hm i j
  simp only [retainedNormalizedNodes, lobattoNodalData, retainedCNormalized]
  rw [show ((lobattoNode (N + 1) (by omega) (x i.castSucc) (x i.succ) j : ℝ) : ℂ) =
      ((retainedNode hN x i j : ℝ) : ℂ) from rfl,
    retainedCInnerIntegral_ofReal hm v i hu, ← Complex.ofReal_sub, ← Complex.ofReal_sinh,
    ← Complex.ofReal_inv, Complex.coe_smul]

/-- The complex extension agrees with the real piece on the real axis. -/
theorem retainedCPiece_ofReal (i : Fin M) (u : ℝ) :
    retainedCPiece hN s x v i (u : ℂ) = retainedPiece hN s x v i u := by
  have hab := retainedMesh_lt hm i
  rw [retainedCPiece, retainedPiece, lobattoInterpolateC_ofReal hN hab, ← Complex.ofReal_sub,
    ← Complex.ofReal_sinh, Complex.coe_smul]

/-- **Agreement with the stored operator**: on the real subinterval `I_ι`, the complex extension
`retainedCPiece` is the stored retained correction `𝒰 f`. -/
theorem retainedCPiece_eq_retainedCorrection (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedCPiece hN s x v i (u : ℂ) = retainedCorrection hN s x v u := by
  rw [retainedCPiece_ofReal hm v i u, retainedCorrection_on_panel hm v i hu]

omit hm in
/-- Linearity of the complex extension in the nodal data. -/
theorem retainedCPiece_sub (w : Fin M → Fin (N + 1) → V) (i : Fin M) (z : ℂ) :
    retainedCPiece hN s x (v - w) i z = retainedCPiece hN s x v i z - retainedCPiece hN s x w i z := by
  have h1 : lobattoInterpolateC N (x i.castSucc) (x i.succ)
        (retainedNormalizedNodes hN s x v i - retainedNormalizedNodes hN s x w i) z =
      lobattoInterpolateC N (x i.castSucc) (x i.succ) (retainedNormalizedNodes hN s x v i) z -
        lobattoInterpolateC N (x i.castSucc) (x i.succ) (retainedNormalizedNodes hN s x w i) z := by
    unfold lobattoInterpolateC chebyshevReconstructC
    have hc := (lobattoChebyshevCoefficientLinear (N := N) (E := V)).map_sub
      (retainedNormalizedNodes hN s x v i) (retainedNormalizedNodes hN s x w i)
    change lobattoChebyshevCoefficient N _ = lobattoChebyshevCoefficient N _ -
      lobattoChebyshevCoefficient N _ at hc
    rw [hc]
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  unfold retainedCPiece
  rw [retainedNormalizedNodes_sub hN s x v w i, h1, smul_sub]

end Basic

section Deriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N M : ℕ}
  (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (v : Fin M → Fin (N + 1) → V)

/-- The complex inner integral is complex differentiable with derivative the polynomial
`ℐ_{J,I_ι} f`. -/
theorem hasDerivAt_retainedCInnerIntegral (i : Fin M) (z : ℂ) :
    HasDerivAt (retainedCInnerIntegral hN x v i)
      (lobattoInterpolateC N (x i.castSucc) (x i.succ) (v i) z) z := by
  unfold retainedCInnerIntegral
  exact (hasDerivAt_integratedChebyshevC _ _ _ z).const_add _

/-- Derivative of the complex piece:
`cosh(z - s) ℐ g(z) + sinh(z - s) (ℐ g)'(z)`. -/
theorem hasDerivAt_retainedCPiece (i : Fin M) (z : ℂ) :
    HasDerivAt (retainedCPiece hN s x v i)
      (Complex.sinh (z - (s : ℂ)) •
          chebyshevReconstructDerivC (x i.castSucc) (x i.succ)
            (lobattoChebyshevCoefficient N (retainedNormalizedNodes hN s x v i)) z +
        Complex.cosh (z - (s : ℂ)) •
          lobattoInterpolateC N (x i.castSucc) (x i.succ) (retainedNormalizedNodes hN s x v i) z) z := by
  have h1 : HasDerivAt (fun y : ℂ => Complex.sinh (y - (s : ℂ))) (Complex.cosh (z - (s : ℂ))) z :=
    (Complex.hasDerivAt_sinh (z - (s : ℂ))).comp_sub_const z (s : ℂ)
  have h2 := hasDerivAt_lobattoInterpolateC N (x i.castSucc) (x i.succ)
    (retainedNormalizedNodes hN s x v i) z
  exact h1.smul h2 |>.congr_deriv (by rw [add_comm])

/-- The normalized integral is complex differentiable wherever `ω_z ≠ 0`. -/
theorem differentiableAt_retainedCNormalized (i : Fin M) {z : ℂ}
    (hz : Complex.sinh (z - (s : ℂ)) ≠ 0) :
    DifferentiableAt ℂ (retainedCNormalized hN s x v i) z := by
  have h1 : DifferentiableAt ℂ (fun y : ℂ => Complex.sinh (y - (s : ℂ))) z :=
    ((Complex.hasDerivAt_sinh (z - (s : ℂ))).comp_sub_const z (s : ℂ)).differentiableAt
  exact (h1.inv hz).smul (hasDerivAt_retainedCInnerIntegral hN x v i z).differentiableAt

end Deriv

end SqrtDiffusion.Predictor
