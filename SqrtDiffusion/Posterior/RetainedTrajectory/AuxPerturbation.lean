import SqrtDiffusion.Posterior.RetainedTrajectory.Bounds

/-!
# The retained auxiliary map, its derivative and Frobenius bound (Tracks B1/B2)

The auxiliary points of the posterior tests, formed with the ellipse parameter `ρ`
(`eq:scaled-chebyshev-coefficient`, `eq:approximate-auxiliary-points`), are
`x^{aux}_{ι,r,±}(z) = Z^E(u₊)(z) ± ω_{u₊} β_g(z)` with the scaled Chebyshev coefficient
`β_g(z) = 𝒱_{ι,r}^{(ρ)} ζ^{[k]}(z)` of the nodal field `ζ^{[k]}` of the exact-score iterate
(`retainedCmpNodalField`).  The point on the segment of an equal-time test is
`Z^E(u₊) + θ(x^{aux} − Z^E(u₊))`, `0 ≤ θ ≤ 1`.

Because `𝒱` is a linear form with scalar weights independent of `z` (`LinearForms.lean`):

* `retainedCmpAuxCoefficientDeriv` — `𝒱` applied to the operator-valued nodal data `D_zζ` — is the
  Fréchet derivative of `β_g` in `z` (`hasFDerivAt_retainedCmpAuxCoefficient`);
* the operator-norm and **Frobenius** bounds of `D_zβ_g` at `ρ_J` follow from the log-free coefficient
  bound `‖𝒱f‖ ≤ 8 C_* e^{c_ρ} J ‖f‖_nodes` (`rhoJ^r ≤ e^{c_ρ}`), applied to the nodal data
  `D_zζ` (resp. their entry-wise flattening), with explicit constants;
* the same bounds hold for the θ-segment with the factor `θ|σ ω_{u₊}|`.
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.RetainedComparison

open SqrtDiffusion.Predictor SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)

/-! ### Definitions -/

/-- The scaled Chebyshev coefficient `β_g(z) = 𝒱_{ι,r}^{(ρ)} ζ^{[k]}(z)` of the next update of the
exact-score iterate started at `z`. -/
def retainedCmpAuxCoefficient (Cstar ρ : ℝ) (k : ℕ) (i : Fin M) (r : Fin (N + 1))
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  retainedScaledCoefficient hN s x (retainedCmpNodalField prior hN s x k z) Cstar ρ i r

/-- `D_zβ_g`: the coefficient map `𝒱` applied to the operator-valued nodal data `D_zζ^{[k]}`. -/
def retainedCmpAuxCoefficientDeriv (Cstar ρ : ℝ) (k : ℕ) (i : Fin M) (r : Fin (N + 1))
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  retainedScaledCoefficient hN s x (retainedCmpNodalFieldDeriv prior hN s x k z) Cstar ρ i r

/-- The auxiliary map at the Euler look-ahead increment `τ₊` (`u₊ = s + τ₊`, `τ₊ = 3h`) with the
signed scalar factor `a = σ ω_{u₊}`: `z ↦ Z^E(u₊)(z) + a β_g(z)`.  The θ-segment has `a = θ σ ω_{u₊}`. -/
def retainedCmpAuxMap (τp a Cstar ρ : ℝ) (k : ℕ) (i : Fin M) (r : Fin (N + 1))
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  eulerMap prior s τp z + a • retainedCmpAuxCoefficient prior hN s x Cstar ρ k i r z

/-- The aux perturbation `Δ(z) = a β_g(z)` of the Euler map. -/
def retainedCmpAuxPerturbation (a Cstar ρ : ℝ) (k : ℕ) (i : Fin M) (r : Fin (N + 1))
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  a • retainedCmpAuxCoefficient prior hN s x Cstar ρ k i r z

/-- Its derivative `DΔ(z) = a D_zβ_g(z)`. -/
def retainedCmpAuxPerturbationDeriv (a Cstar ρ : ℝ) (k : ℕ) (i : Fin M) (r : Fin (N + 1))
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  a • retainedCmpAuxCoefficientDeriv prior hN s x Cstar ρ k i r z

/-- The point on the segment of the equal-time test, `Z^E(u₊) + θ σ ω_{u₊} β_g`, `0 ≤ θ ≤ 1`. -/
def retainedCmpAuxSegment (τp σ ωp θ Cstar ρ : ℝ) (k : ℕ) (i : Fin M) (r : Fin (N + 1))
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  retainedCmpAuxMap prior hN s x τp (θ * (σ * ωp)) Cstar ρ k i r z

theorem retainedCmpAuxMap_eq_euler_add (τp a Cstar ρ : ℝ) (k : ℕ) (i : Fin M)
    (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    retainedCmpAuxMap prior hN s x τp a Cstar ρ k i r z =
      eulerMap prior s τp z + retainedCmpAuxPerturbation prior hN s x a Cstar ρ k i r z := rfl

/-- **The auxiliary map is the retained auxiliary point** (`retainedAuxPoint`,
`eq:reference-auxiliary-points`) of the exact-score nodal data, with Euler look-ahead point
`Z^E(u₊) = eulerMap`. -/
theorem retainedCmpAuxMap_eq_retainedAuxPoint (τp Cstar ρ ωp σ : ℝ) (k : ℕ) (i : Fin M)
    (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    retainedCmpAuxMap prior hN s x τp (σ * ωp) Cstar ρ k i r z =
      retainedAuxPoint hN s x
        (retainedNodalData hN s x (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
          (retainedPicard hN s x z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k))
        Cstar ρ ωp σ (eulerMap prior s τp z) i r := rfl

/-- The Euler look-ahead point `Z^E(u₊)` at `u₊ = s + τ₊` is the Euler map. -/
theorem directEulerCurve_eq_eulerMap (τp : ℝ) (z : EuclideanSpace ℝ ι) :
    directEulerCurve s z (Channel.posteriorMean prior s z) (s + τp) = eulerMap prior s τp z := by
  simp [directEulerCurve, eulerMap]

theorem retainedCmpAuxSegment_one (τp σ ωp Cstar ρ : ℝ) (k : ℕ) (i : Fin M) (r : Fin (N + 1))
    (z : EuclideanSpace ℝ ι) :
    retainedCmpAuxSegment prior hN s x τp σ ωp 1 Cstar ρ k i r z =
      retainedCmpAuxMap prior hN s x τp (σ * ωp) Cstar ρ k i r z := by
  simp [retainedCmpAuxSegment]

theorem retainedCmpAuxSegment_zero (τp σ ωp Cstar ρ : ℝ) (k : ℕ) (i : Fin M) (r : Fin (N + 1))
    (z : EuclideanSpace ℝ ι) :
    retainedCmpAuxSegment prior hN s x τp σ ωp 0 Cstar ρ k i r z = eulerMap prior s τp z := by
  simp [retainedCmpAuxSegment, retainedCmpAuxMap]

/-! ### The Fréchet derivative -/

/-- The scaled coefficient `β_g` is differentiable in the starting point with derivative
`𝒱 (D_zζ^{[k]})`: the scalar weights of `𝒱` commute with differentiation in `z`. -/
theorem hasFDerivAt_retainedCmpAuxCoefficient (hp : MemLp id 2 prior) (Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (retainedCmpAuxCoefficient prior hN s x Cstar ρ k i r)
      (retainedCmpAuxCoefficientDeriv prior hN s x Cstar ρ k i r z) z := by
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin M × Fin (N + 1))),
      HasFDerivAt (fun z' => (retainedCmpScaledWeight hN s x Cstar ρ i r p) •
          retainedCmpField prior hN s x k (retainedNode hN x p.1 p.2) z')
        ((retainedCmpScaledWeight hN s x Cstar ρ i r p) •
          retainedCmpFieldDeriv prior hN s x k (retainedNode hN x p.1 p.2) z) z := fun p _ =>
    (hasFDerivAt_retainedCmpField prior hN s x hp k (retainedNode hN x p.1 p.2) z).const_smul
      (retainedCmpScaledWeight hN s x Cstar ρ i r p)
  have hsum := HasFDerivAt.fun_sum hterm
  have e1 : retainedCmpAuxCoefficient prior hN s x Cstar ρ k i r = fun z' =>
      ∑ p : Fin M × Fin (N + 1), (retainedCmpScaledWeight hN s x Cstar ρ i r p) •
        retainedCmpField prior hN s x k (retainedNode hN x p.1 p.2) z' := by
    funext z'
    exact retainedScaledCoefficient_eq_sum hN s x (retainedCmpNodalField prior hN s x k z') Cstar ρ
      i r
  have e2 : retainedCmpAuxCoefficientDeriv prior hN s x Cstar ρ k i r z =
      ∑ p : Fin M × Fin (N + 1), (retainedCmpScaledWeight hN s x Cstar ρ i r p) •
        retainedCmpFieldDeriv prior hN s x k (retainedNode hN x p.1 p.2) z :=
    retainedScaledCoefficient_eq_sum hN s x (retainedCmpNodalFieldDeriv prior hN s x k z) Cstar ρ
      i r
  rw [e1, e2]
  exact hsum

theorem continuous_retainedCmpAuxCoefficient (hp : MemLp id 2 prior) (Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) :
    Continuous (retainedCmpAuxCoefficient prior hN s x Cstar ρ k i r) :=
  continuous_iff_continuousAt.mpr fun z =>
    (hasFDerivAt_retainedCmpAuxCoefficient prior hN s x hp Cstar ρ k i r z).continuousAt

theorem measurable_retainedCmpAuxCoefficient (hp : MemLp id 2 prior) (Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) :
    Measurable (retainedCmpAuxCoefficient prior hN s x Cstar ρ k i r) :=
  (continuous_retainedCmpAuxCoefficient prior hN s x hp Cstar ρ k i r).measurable

theorem hasFDerivAt_retainedCmpAuxPerturbation (hp : MemLp id 2 prior) (a Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (retainedCmpAuxPerturbation prior hN s x a Cstar ρ k i r)
      (retainedCmpAuxPerturbationDeriv prior hN s x a Cstar ρ k i r z) z :=
  (hasFDerivAt_retainedCmpAuxCoefficient prior hN s x hp Cstar ρ k i r z).const_smul a

theorem measurable_retainedCmpAuxPerturbation (hp : MemLp id 2 prior) (a Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) :
    Measurable (retainedCmpAuxPerturbation prior hN s x a Cstar ρ k i r) :=
  (measurable_retainedCmpAuxCoefficient prior hN s x hp Cstar ρ k i r).const_smul a

/-- The derivative of the auxiliary map is `D_zZ^E(u₊) + a D_zβ_g`. -/
theorem hasFDerivAt_retainedCmpAuxMap (hp : MemLp id 2 prior) (τp a Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (retainedCmpAuxMap prior hN s x τp a Cstar ρ k i r)
      (eulerJacobian prior s τp z + retainedCmpAuxPerturbationDeriv prior hN s x a Cstar ρ k i r z)
      z :=
  hasFDerivAt_eulerMap_add prior hp s τp
    (hasFDerivAt_retainedCmpAuxPerturbation prior hN s x hp a Cstar ρ k i r z)

theorem measurable_retainedCmpAuxMap (hp : MemLp id 2 prior) (τp a Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) :
    Measurable (retainedCmpAuxMap prior hN s x τp a Cstar ρ k i r) :=
  (measurable_eulerMap prior hp s τp).add
    (measurable_retainedCmpAuxPerturbation prior hN s x hp a Cstar ρ k i r)

/-- The θ-segment point `Z^E(u₊) + θ σ ω_{u₊} β_g` is differentiable in the starting point with
derivative `D_zZ^E(u₊) + θ σ ω_{u₊} D_zβ_g`. -/
theorem hasFDerivAt_retainedCmpAuxSegment (hp : MemLp id 2 prior) (τp σ ωp θ Cstar ρ : ℝ)
    (k : ℕ) (i : Fin M) (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (retainedCmpAuxSegment prior hN s x τp σ ωp θ Cstar ρ k i r)
      (eulerJacobian prior s τp z +
        (θ * (σ * ωp)) • retainedCmpAuxCoefficientDeriv prior hN s x Cstar ρ k i r z) z :=
  hasFDerivAt_retainedCmpAuxMap prior hN s x hp τp (θ * (σ * ωp)) Cstar ρ k i r z

/-! ### Bounds at `ρ_J` (log-free, `ρ_J^r ≤ e^{c_ρ}`) -/

section Bounds

variable {h : ℝ} (hm : RetainedMeshHyp s h x)

include hm

/-- **Size of the scaled coefficient**: `|β_g| ≤ 8 C_* e^{c_ρ} J B` for `|ζ_{u}| ≤ B` at the nodes of
the subintervals `k' ≤ ι` (`eq:picard-narrow-operators`, `ρ = ρ_J`). -/
theorem norm_retainedCmpAuxCoefficient_rhoJ_le (Cstar cρ : ℝ) (k : ℕ) (i : Fin M)
    (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {B : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ)
    (hB : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      ‖retainedCmpField prior hN s x k (retainedNode hN x k' j) z‖ ≤ B) :
    ‖retainedCmpAuxCoefficient prior hN s x Cstar (rhoJ cρ (N + 1)) k i r z‖ ≤
      8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B :=
  norm_retainedScaledCoefficient_rhoJ_le_logFree hN hm _ i r hC hc fun k' hk' =>
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hB i le_rfl 0))).mpr (hB k' hk')

/-- **Operator norm of `D_zβ_g`**: `‖D_zβ_g‖ ≤ 8 C_* e^{c_ρ} J B` for `‖D_zζ_u‖ ≤ B` at the nodes of
the subintervals `k' ≤ ι`. -/
theorem norm_retainedCmpAuxCoefficientDeriv_rhoJ_le (Cstar cρ : ℝ) (k : ℕ) (i : Fin M)
    (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {B : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ)
    (hB : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      ‖retainedCmpFieldDeriv prior hN s x k (retainedNode hN x k' j) z‖ ≤ B) :
    ‖retainedCmpAuxCoefficientDeriv prior hN s x Cstar (rhoJ cρ (N + 1)) k i r z‖ ≤
      8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B :=
  norm_retainedScaledCoefficient_rhoJ_le_logFree hN hm _ i r hC hc fun k' hk' =>
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hB i le_rfl 0))).mpr (hB k' hk')

omit hm in
/-- Flattening commutes with the scaled coefficient map (it is a finite sum with scalar weights). -/
theorem clmFlat_retainedScaledCoefficient [DecidableEq ι] (Cstar ρ : ℝ) (i : Fin M)
    (r : Fin (N + 1))
    (A : Fin M → Fin (N + 1) → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :
    clmFlat (retainedScaledCoefficient hN s x A Cstar ρ i r) =
      retainedScaledCoefficient hN s x (fun a b => clmFlat (A a b)) Cstar ρ i r := by
  rw [retainedScaledCoefficient_eq_sum, retainedScaledCoefficient_eq_sum, map_sum]
  simp only [map_smul]

variable [DecidableEq ι]

/-- **Frobenius norm of `D_zβ_g`** (θ = 1, `ρ = ρ_J`): `|D_zβ_g|_F ≤ 8 C_* e^{c_ρ} J B_F` for
`|D_zζ_u|_F ≤ B_F` at the nodes of the subintervals `k' ≤ ι`. -/
theorem sqrt_clmFrobeniusSq_retainedCmpAuxCoefficientDeriv_rhoJ_le (Cstar cρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {B : ℝ} (hC : 0 ≤ Cstar)
    (hc : 0 ≤ cρ)
    (hB : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      Real.sqrt (clmFrobeniusSq (retainedCmpFieldDeriv prior hN s x k (retainedNode hN x k' j) z)) ≤
        B) :
    Real.sqrt (clmFrobeniusSq
      (retainedCmpAuxCoefficientDeriv prior hN s x Cstar (rhoJ cρ (N + 1)) k i r z)) ≤
      8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B := by
  rw [← norm_clmFlat]
  unfold retainedCmpAuxCoefficientDeriv
  rw [clmFlat_retainedScaledCoefficient]
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB i le_rfl 0)
  exact norm_retainedScaledCoefficient_rhoJ_le_logFree hN hm _ i r hC hc fun k' hk' =>
    (pi_norm_le_iff_of_nonneg hB0).mpr fun j => by
      show ‖clmFlat (retainedCmpFieldDeriv prior hN s x k (retainedNode hN x k' j) z)‖ ≤ B
      rw [norm_clmFlat]; exact hB k' hk' j

/-- **Frobenius norm of the aux perturbation derivative**, for every scalar factor `a`
(`a = σ ω_{u₊}` at the auxiliary point, `a = θ σ ω_{u₊}` on the θ-segment):
`|DΔ|_F ≤ |a| · 8 C_* e^{c_ρ} J B_F`. -/
theorem sqrt_clmFrobeniusSq_retainedCmpAuxPerturbationDeriv_rhoJ_le (a Cstar cρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {B : ℝ} (hC : 0 ≤ Cstar)
    (hc : 0 ≤ cρ)
    (hB : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      Real.sqrt (clmFrobeniusSq (retainedCmpFieldDeriv prior hN s x k (retainedNode hN x k' j) z)) ≤
        B) :
    Real.sqrt (clmFrobeniusSq
      (retainedCmpAuxPerturbationDeriv prior hN s x a Cstar (rhoJ cρ (N + 1)) k i r z)) ≤
      |a| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B) := by
  unfold retainedCmpAuxPerturbationDeriv
  rw [sqrt_clmFrobeniusSq_smul]
  exact mul_le_mul_of_nonneg_left
    (sqrt_clmFrobeniusSq_retainedCmpAuxCoefficientDeriv_rhoJ_le prior hN s x hm Cstar cρ k i r z
      hC hc hB) (abs_nonneg _)

omit [DecidableEq ι] in
/-- Size of the aux perturbation: `|Δ| = |a| |β_g| ≤ |a| · 8 C_* e^{c_ρ} J B`. -/
theorem norm_retainedCmpAuxPerturbation_rhoJ_le (a Cstar cρ : ℝ) (k : ℕ) (i : Fin M)
    (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {B : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ)
    (hB : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      ‖retainedCmpField prior hN s x k (retainedNode hN x k' j) z‖ ≤ B) :
    ‖retainedCmpAuxPerturbation prior hN s x a Cstar (rhoJ cρ (N + 1)) k i r z‖ ≤
      |a| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B) := by
  unfold retainedCmpAuxPerturbation
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_retainedCmpAuxCoefficient_rhoJ_le prior hN s x hm Cstar cρ k i r z hC hc hB)
    (abs_nonneg _)

omit [DecidableEq ι] in
/-- Operator norm of the aux perturbation derivative. -/
theorem norm_retainedCmpAuxPerturbationDeriv_rhoJ_le (a Cstar cρ : ℝ) (k : ℕ) (i : Fin M)
    (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {B : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ)
    (hB : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      ‖retainedCmpFieldDeriv prior hN s x k (retainedNode hN x k' j) z‖ ≤ B) :
    ‖retainedCmpAuxPerturbationDeriv prior hN s x a Cstar (rhoJ cρ (N + 1)) k i r z‖ ≤
      |a| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B) := by
  unfold retainedCmpAuxPerturbationDeriv
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_retainedCmpAuxCoefficientDeriv_rhoJ_le prior hN s x hm Cstar cρ k i r z hC hc hB)
    (abs_nonneg _)

/-- **Frobenius bound for `DΔ` from covariance and Jacobian bounds** (the form used by
`prop:approximate-exact-counterpart`): if the posterior covariances at the nodes along the iterate
`Z^{[k]}` and at `(s,z)` have Frobenius norm at most `L_F`, and `‖D_zZ^{[k]}_u − I‖ ≤ D` at the nodes
of the subintervals `k' ≤ ι`, then
`|DΔ|_F ≤ |a| · 8 C_* e^{c_ρ} J · L_F (1 + D + e^h)`. -/
theorem sqrt_clmFrobeniusSq_retainedCmpAuxPerturbationDeriv_of_covariance (a Cstar cρ : ℝ)
    (k : ℕ) (i : Fin M) (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {LF D : ℝ} (hC : 0 ≤ Cstar)
    (hc : 0 ≤ cρ)
    (hCt : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior (retainedNode hN x k' j)
        (retainedCmpPicard prior hN s x k (retainedNode hN x k' j) z))) ≤ LF)
    (hCs : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s z)) ≤ LF)
    (hJ : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      ‖retainedCmpJacobian prior hN s x k (retainedNode hN x k' j) z - 1‖ ≤ D) :
    Real.sqrt (clmFrobeniusSq
      (retainedCmpAuxPerturbationDeriv prior hN s x a Cstar (rhoJ cρ (N + 1)) k i r z)) ≤
      |a| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * (LF * (1 + D + Real.exp h))) := by
  refine sqrt_clmFrobeniusSq_retainedCmpAuxPerturbationDeriv_rhoJ_le prior hN s x hm a Cstar cρ k
    i r z hC hc fun k' hk' j => ?_
  have h1 := retainedCmpFieldDeriv_frobenius_le prior hN s x k (retainedNode hN x k' j) z
    (hCt k' hk' j) hCs (hJ k' hk' j)
  have hLF : 0 ≤ LF := (Real.sqrt_nonneg _).trans hCs
  have hexp : Real.exp (retainedNode hN x k' j - s) ≤ Real.exp h := by
    have hmem : retainedNode hN x k' j ∈ Icc s (s + h) := retainedPicardNode_mem hN hm (k', j)
    exact Real.exp_le_exp.mpr (by linarith [hmem.2])
  refine h1.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hexp hLF]

omit [DecidableEq ι] in
/-- Operator-norm analogue of `sqrt_clmFrobeniusSq_retainedCmpAuxPerturbationDeriv_of_covariance`. -/
theorem norm_retainedCmpAuxPerturbationDeriv_of_covariance (a Cstar cρ : ℝ)
    (k : ℕ) (i : Fin M) (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {L D : ℝ} (hC : 0 ≤ Cstar)
    (hc : 0 ≤ cρ)
    (hCt : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      ‖Channel.posteriorCovariance prior (retainedNode hN x k' j)
        (retainedCmpPicard prior hN s x k (retainedNode hN x k' j) z)‖ ≤ L)
    (hCs : ‖Channel.posteriorCovariance prior s z‖ ≤ L)
    (hJ : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      ‖retainedCmpJacobian prior hN s x k (retainedNode hN x k' j) z - 1‖ ≤ D) :
    ‖retainedCmpAuxPerturbationDeriv prior hN s x a Cstar (rhoJ cρ (N + 1)) k i r z‖ ≤
      |a| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * (L * (1 + D + Real.exp h))) := by
  refine norm_retainedCmpAuxPerturbationDeriv_rhoJ_le prior hN s x hm a Cstar cρ k
    i r z hC hc fun k' hk' j => ?_
  have h1 := retainedCmpFieldDeriv_norm_le prior hN s x k (retainedNode hN x k' j) z
    (hCt k' hk' j) hCs (hJ k' hk' j)
  have hL : 0 ≤ L := (norm_nonneg _).trans hCs
  have hexp : Real.exp (retainedNode hN x k' j - s) ≤ Real.exp h := by
    have hmem : retainedNode hN x k' j ∈ Icc s (s + h) := retainedPicardNode_mem hN hm (k', j)
    exact Real.exp_le_exp.mpr (by linarith [hmem.2])
  refine h1.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hexp hL]

/-- **θ-segment, Frobenius bound** (uniform in `θ ∈ [0,1]`, `|σ| ≤ 1`): the derivative of the segment
perturbation `θ σ ω_{u₊} β_g` has `|·|_F ≤ |ω_{u₊}| · 8 C_* e^{c_ρ} J B_F`. -/
theorem sqrt_clmFrobeniusSq_retainedCmpAuxSegmentDeriv_rhoJ_le (σ ωp θ Cstar cρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {B : ℝ} (hC : 0 ≤ Cstar)
    (hc : 0 ≤ cρ) (hθ : θ ∈ Icc (0 : ℝ) 1) (hσ : |σ| ≤ 1)
    (hB : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      Real.sqrt (clmFrobeniusSq (retainedCmpFieldDeriv prior hN s x k (retainedNode hN x k' j) z)) ≤
        B) :
    Real.sqrt (clmFrobeniusSq
      (retainedCmpAuxPerturbationDeriv prior hN s x (θ * (σ * ωp)) Cstar (rhoJ cρ (N + 1)) k i r
        z)) ≤
      |ωp| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B) := by
  refine (sqrt_clmFrobeniusSq_retainedCmpAuxPerturbationDeriv_rhoJ_le prior hN s x hm _ Cstar cρ k
    i r z hC hc hB).trans ?_
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB i le_rfl 0)
  have hK : 0 ≤ 8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B := by positivity
  have ha : |θ * (σ * ωp)| ≤ |ωp| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hθ.1]
    have h0 := abs_nonneg ωp
    have h1 : |σ| * |ωp| ≤ 1 * |ωp| := mul_le_mul_of_nonneg_right hσ h0
    calc θ * (|σ| * |ωp|) ≤ 1 * (1 * |ωp|) :=
          mul_le_mul hθ.2 h1 (mul_nonneg (abs_nonneg σ) h0) zero_le_one
      _ = |ωp| := by ring
  exact mul_le_mul_of_nonneg_right ha hK

end Bounds

end SqrtDiffusion.RetainedComparison
