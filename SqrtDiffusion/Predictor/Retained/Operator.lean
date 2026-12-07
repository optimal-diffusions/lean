import SqrtDiffusion.Predictor.Retained.Mesh
import SqrtDiffusion.Predictor.Retained.Markov
import SqrtDiffusion.Predictor.PiecewiseIntegral
import SqrtDiffusion.Predictor.PanelIntegral
import SqrtDiffusion.Predictor.ChebyshevCoefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The retained nested Picard operator `𝒰`

Formalization of the numerical rule of `sec:picard-details` and the maps of
`eq:picard-correction-map`, `eq:picard-correction-expansion`, `eq:coefficient-map`:

`(𝒰 f)(u) = ω_u ℐ_{J,I_ι}[ ω^{-1}(u') ∫_{s+τ₀}^{u'} (ℐ_J f)(u'') du'' ](u)`,  `u ∈ I_ι`,

with `ω_u = sinh(u - s)`, `(𝒰 f)(u) = 0` on the startup interval, `ℐ_J` the piecewise Lobatto
interpolant on the subintervals `I_ι` and `ℐ_{J,I_ι}` the Lobatto interpolant on `I_ι`.

Everything is generic in the strictly increasing breakpoint chain `x_0 < … < x_M`
(`x_ι = s + τ_ι` for the retained geometric mesh, `retainedEndpoint`), and in `J = N + 1` nodes.
The data are the nodal arrays `v ι j = f(u_{ι,j})`, `j = 0..N`, of each subinterval (a shared
breakpoint is a node of two subintervals; independent arrays allow the one-sided analysis).

The inner integral reuses the exact integrated Lobatto interpolant `integratedLobatto` and the
clamped sum `piecewisePrimitive`; the outer interpolation reuses `lobattoInterpolate`;
the Chebyshev coefficients `g_{ι,r}` reuse `lobattoChebyshevCoefficient`.
The correction is the clamped telescoping sum of the pieces, so it is continuous, vanishes on the
startup interval and equals the piece `ω_u ℐ_{J,I_ι}[…](u)` on each closed `I_ι`
(`retainedCorrection_on_panel`).
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ}

/-- Hypotheses on the breakpoint chain `x_0 < … < x_M` of a step `[s, s+h]` with startup
interval `[s, x_0]`: strictly increasing, `s < x_0`, `x_M = s + h`, `M ≥ 1`, and the geometric
width comparisons `x_{ι+1} - s ≤ 2 (x_ι - s)` and `(2/5)(x_ι - s) ≤ x_{ι+1} - x_ι`.
All are proved for the retained geometric mesh (`retainedGeometricMeshHyp`). -/
structure RetainedMeshHyp (s h : ℝ) (x : Fin (M + 1) → ℝ) : Prop where
  strictMono : StrictMono x
  start_lt : s < x 0
  last_eq : x (Fin.last M) = s + h
  pos : 0 < M
  grow : ∀ i : Fin M, x i.succ - s ≤ 2 * (x i.castSucc - s)
  width : ∀ i : Fin M, (2 / 5) * (x i.castSucc - s) ≤ x i.succ - x i.castSucc

/-- The retained geometric mesh satisfies the hypotheses. -/
theorem retainedGeometricMeshHyp {s τ₀ h : ℝ} (hτ : 0 < τ₀) (hh : 2 * τ₀ ≤ h) :
    RetainedMeshHyp s h (retainedEndpoint s τ₀ h) where
  strictMono := retainedEndpoint_strictMono hτ hh
  start_lt := s_lt_retainedEndpoint hτ hh 0
  last_eq := retainedEndpoint_last hτ hh
  pos := retainedIotaMax_pos hτ hh
  grow := retainedEndpoint_succ_sub_le hτ hh
  width := two_fifths_retainedWidth hτ hh

/-! ### Telescoping -/

omit [NormedSpace ℝ E] in
theorem retained_sum_ite_lt_succ_sub (a : Fin (M + 1) → E) (i : Fin M) :
    ∑ k : Fin M, (if k < i then a k.succ - a k.castSucc else 0) = a i.castSucc - a 0 := by
  classical
  let a' : ℕ → E := fun n => if h : n < M + 1 then a ⟨n, h⟩ else 0
  have ha1 : ∀ k : Fin M, a k.succ = a' ((k : ℕ) + 1) := fun k => by
    simp only [a', Nat.add_lt_add_iff_right, k.isLt, dite_true]
    rfl
  have ha0 : ∀ k : Fin M, a k.castSucc = a' (k : ℕ) := fun k => by
    have : (k : ℕ) < M + 1 := by omega
    simp only [a', this, dite_true]
    rfl
  have key : ∑ k : Fin M, (if k < i then a k.succ - a k.castSucc else 0) =
      ∑ k : Fin M, (fun n : ℕ => if n < (i : ℕ) then a' (n + 1) - a' n else 0) (k : ℕ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.val_fin_lt, ha1, ha0]
  rw [key, Fin.sum_univ_eq_sum_range (fun n : ℕ => if n < (i : ℕ) then a' (n + 1) - a' n else 0) M,
    ← Finset.sum_filter]
  have hfilter : (Finset.range M).filter (fun n => n < (i : ℕ)) = Finset.range i := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    have := i.isLt
    omega
  rw [hfilter, Finset.sum_range_sub (fun n => a' n) (i : ℕ)]
  have h0 : a' 0 = a 0 := by simp [a']
  rw [h0, ← ha0 i]

/-! ### Definitions -/

section Defs

variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (v : Fin M → Fin (N + 1) → E)

/-- The inner integral `G(u) = ∫_{x_0}^u (ℐ_J f)(u'') du''` of the piecewise Lobatto interpolant
(exact integrated Lobatto pieces, zero before `x_0 = s + τ₀`, clamped after `x_M`). -/
def retainedInnerIntegral : ℝ → E :=
  piecewisePrimitive x
    (fun i => integratedLobatto (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i))

/-- The `j`-th Lobatto node of the subinterval `I_ι = [x_ι, x_{ι+1}]`. -/
def retainedNode (i : Fin M) (j : Fin (N + 1)) : ℝ :=
  lobattoNode (N + 1) (by omega) (x i.castSucc) (x i.succ) j

/-- The nodal values of the normalized integral `g(u') = ω_{u'}^{-1} ∫_{x_0}^{u'} ℐ_J f` at the
nodes of `I_ι`, with `ω_u = sinh(u - s)`. -/
def retainedNormalizedNodes (i : Fin M) : Fin (N + 1) → E := fun j =>
  (Real.sinh (retainedNode hN x i j - s))⁻¹ • retainedInnerIntegral hN x v (retainedNode hN x i j)

/-- The piece `u ↦ ω_u ℐ_{J,I_ι}[g](u)` of the correction on the subinterval `I_ι`
(a function on all of `ℝ`). -/
def retainedPiece (i : Fin M) (u : ℝ) : E :=
  Real.sinh (u - s) • lobattoInterpolate (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ)
    (retainedNormalizedNodes hN s x v i) u

/-- **The nested operator** `𝒰 f` of `eq:picard-correction-map`, applied to the nodal data `v`:
`ω_u ℐ_{J,I_ι}[ω^{-1}∫_{s+τ₀}^{u'} ℐ_J f](u)` on `I_ι`, `0` on the startup interval. Outside
`[s, x_M]` it is the clamped continuation (a convenience, not part of the algorithm). -/
def retainedCorrection : ℝ → E := piecewisePrimitive x (retainedPiece hN s x v)

/-- The Chebyshev coefficients `g_{ι,r}(f)` of the normalized correction `(𝒰 f)/ω` on `I_ι`
(`eq:picard-correction-expansion`). -/
def retainedCoefficient (i : Fin M) (r : Fin (N + 1)) : E :=
  lobattoChebyshevCoefficient N (retainedNormalizedNodes hN s x v i) r

/-- The coefficient map `𝒱_{ι,r}^{(ρ)} f = C_* J ρ^r g_{ι,r}(f)` of `eq:coefficient-map`
(`J = N + 1`; `C_*` and `ρ` are parameters, `ρ ∈ {ρ_J, ρ_*}`). -/
def retainedScaledCoefficient (Cstar ρ : ℝ) (i : Fin M) (r : Fin (N + 1)) : E :=
  (Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ)) • retainedCoefficient hN s x v i r

/-- The derivative of the piece `ω_u ℐ_{J,I_ι}[g](u)`:
`cosh(u-s) ℐ g(u) + sinh(u-s) (ℐ g)'(u)`. -/
def retainedPieceDeriv (i : Fin M) (u : ℝ) : E :=
  Real.cosh (u - s) • lobattoInterpolate (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ)
      (retainedNormalizedNodes hN s x v i) u +
    Real.sinh (u - s) • retainedLobattoDeriv hN (x i.castSucc) (x i.succ)
      (retainedNormalizedNodes hN s x v i) u

end Defs

/-- Scaled Chebyshev coefficient auxiliary points of `eq:reference-auxiliary-points`:
`x^{aux}_{ι,r,±} = Z^E(u_+) ± C_* ω_{u_+} J ρ^r ĝ_{ι,r}`; `σ = ±1` is the sign and
`ωp = ω_{u_+} = sinh(u_+ - s)` (`u_+ = s + 3h` in the manuscript). The Euler look-ahead value
`ZE(u_+)` is the argument `zE`. -/
def retainedAuxPoint (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (v : Fin M → Fin (N + 1) → E)
    (Cstar ρ ωp σ : ℝ) (zE : E) (i : Fin M) (r : Fin (N + 1)) : E :=
  zE + (σ * ωp) • retainedScaledCoefficient hN s x v Cstar ρ i r

section Linearity

variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (v w : Fin M → Fin (N + 1) → E)

theorem retained_integratedLobatto_sub (hJ : 2 ≤ N + 1) (a b : ℝ) (p q : Fin (N + 1) → E) (u : ℝ) :
    integratedLobatto hJ a b (p - q) u =
      integratedLobatto hJ a b p u - integratedLobatto hJ a b q u := by
  simp [integratedLobatto, smul_sub, Finset.sum_sub_distrib]

theorem retained_lobattoInterpolate_sub (hJ : 2 ≤ N + 1) (a b : ℝ) (p q : Fin (N + 1) → E) (u : ℝ) :
    lobattoInterpolate hJ a b (p - q) u =
      lobattoInterpolate hJ a b p u - lobattoInterpolate hJ a b q u := by
  simp [lobattoInterpolate, vectorInterpolate, smul_sub, Finset.sum_sub_distrib]

omit [NormedSpace ℝ E] in
theorem retained_piecewisePrimitive_sub (y : Fin (M + 1) → ℝ) (A B : Fin M → ℝ → E) (u : ℝ) :
    piecewisePrimitive y (fun i t => A i t - B i t) u =
      piecewisePrimitive y A u - piecewisePrimitive y B u := by
  simp only [piecewisePrimitive, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

theorem retainedInnerIntegral_sub (u : ℝ) :
    retainedInnerIntegral hN x (v - w) u =
      retainedInnerIntegral hN x v u - retainedInnerIntegral hN x w u := by
  unfold retainedInnerIntegral
  rw [← retained_piecewisePrimitive_sub]
  congr 1
  funext i t
  exact retained_integratedLobatto_sub _ _ _ _ _ _

theorem retainedNormalizedNodes_sub (i : Fin M) :
    retainedNormalizedNodes hN s x (v - w) i =
      retainedNormalizedNodes hN s x v i - retainedNormalizedNodes hN s x w i := by
  funext j
  simp [retainedNormalizedNodes, retainedInnerIntegral_sub, smul_sub]

theorem retainedPiece_sub (i : Fin M) (u : ℝ) :
    retainedPiece hN s x (v - w) i u = retainedPiece hN s x v i u - retainedPiece hN s x w i u := by
  simp only [retainedPiece, retainedNormalizedNodes_sub, retained_lobattoInterpolate_sub _ _ _ _ _, smul_sub]

theorem retainedCorrection_sub (u : ℝ) :
    retainedCorrection hN s x (v - w) u =
      retainedCorrection hN s x v u - retainedCorrection hN s x w u := by
  unfold retainedCorrection
  rw [← retained_piecewisePrimitive_sub]
  congr 1
  funext i t
  exact retainedPiece_sub hN s x v w i t

theorem retainedCoefficient_sub (i : Fin M) (r : Fin (N + 1)) :
    retainedCoefficient hN s x (v - w) i r =
      retainedCoefficient hN s x v i r - retainedCoefficient hN s x w i r := by
  have := map_sub (lobattoChebyshevCoefficientLinear (E := E) N)
    (retainedNormalizedNodes hN s x v i) (retainedNormalizedNodes hN s x w i)
  simp only [retainedCoefficient, retainedNormalizedNodes_sub]
  exact congrFun this r

theorem retainedScaledCoefficient_sub (Cstar ρ : ℝ) (i : Fin M) (r : Fin (N + 1)) :
    retainedScaledCoefficient hN s x (v - w) Cstar ρ i r =
      retainedScaledCoefficient hN s x v Cstar ρ i r -
        retainedScaledCoefficient hN s x w Cstar ρ i r := by
  simp [retainedScaledCoefficient, retainedCoefficient_sub, smul_sub]

theorem retainedPieceDeriv_sub (i : Fin M) (u : ℝ) :
    retainedPieceDeriv hN s x (v - w) i u =
      retainedPieceDeriv hN s x v i u - retainedPieceDeriv hN s x w i u := by
  simp only [retainedPieceDeriv, retainedNormalizedNodes_sub, retained_lobattoInterpolate_sub _ _ _ _ _,
    retainedLobattoDeriv_sub, smul_sub]
  abel

end Linearity

/-! ### Structure of the nested operator -/

section Structure

variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (v : Fin M → Fin (N + 1) → E)

include hm

theorem retainedMesh_lt (i : Fin M) : x i.castSucc < x i.succ :=
  hm.strictMono (Fin.castSucc_lt_succ)

theorem s_lt_retainedMesh (j : Fin (M + 1)) : s < x j :=
  hm.start_lt.trans_le (hm.strictMono.monotone (Fin.zero_le _))

theorem retainedNode_mem (i : Fin M) (j : Fin (N + 1)) :
    retainedNode hN x i j ∈ Icc (x i.castSucc) (x i.succ) :=
  lobattoNode_mem _ _ _ (retainedMesh_lt hm i).le j

theorem s_lt_retainedNode (i : Fin M) (j : Fin (N + 1)) : s < retainedNode hN x i j :=
  (s_lt_retainedMesh hm i.castSucc).trans_le (retainedNode_mem hm i j).1

omit hm in
theorem retainedNode_first (i : Fin M) :
    retainedNode hN x i ⟨0, by omega⟩ = x i.castSucc :=
  lobattoNode_first _ _ _

omit hm in
theorem retainedNode_last (i : Fin M) : retainedNode hN x i (Fin.last N) = x i.succ :=
  lobattoNode_last (J := N + 1) (by omega) _ _

theorem retainedInnerIntegral_of_le {u : ℝ} (hu : u ≤ x 0) :
    retainedInnerIntegral hN x v u = 0 :=
  piecewisePrimitive_of_le x hm.strictMono.monotone _ hu

theorem retainedInnerIntegral_on_panel (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedInnerIntegral hN x v u =
      primitivePrefix x
        (fun k => integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)) i +
      integratedLobatto (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i) u := by
  have := piecewisePrimitive_on_panel x hm.strictMono.monotone
    (fun k => integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)) i hu
  unfold retainedInnerIntegral
  simpa only [integratedLobatto_self, sub_zero] using this

theorem retainedInterp_at_left (i : Fin M) :
    lobattoInterpolate (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ)
        (retainedNormalizedNodes hN s x v i) (x i.castSucc) =
      retainedNormalizedNodes hN s x v i ⟨0, by omega⟩ := by
  have := lobattoInterpolate_at_node (by omega : 2 ≤ N + 1) (retainedMesh_lt hm i)
    (retainedNormalizedNodes hN s x v i) ⟨0, by omega⟩
  rwa [lobattoNode_first] at this

theorem retainedInterp_at_right (i : Fin M) :
    lobattoInterpolate (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ)
        (retainedNormalizedNodes hN s x v i) (x i.succ) =
      retainedNormalizedNodes hN s x v i (Fin.last N) := by
  have := lobattoInterpolate_at_node (by omega : 2 ≤ N + 1) (retainedMesh_lt hm i)
    (retainedNormalizedNodes hN s x v i) (Fin.last N)
  rwa [show lobattoNode (N + 1) (by omega) (x i.castSucc) (x i.succ) (Fin.last N) = x i.succ from
    retainedNode_last (hN := hN) i] at this

/-- At the left breakpoint of `I_ι` the piece equals the inner integral. -/
theorem retainedPiece_left (i : Fin M) :
    retainedPiece hN s x v i (x i.castSucc) = retainedInnerIntegral hN x v (x i.castSucc) := by
  have hpos : 0 < Real.sinh (x i.castSucc - s) :=
    Real.sinh_pos_iff.mpr (sub_pos.mpr (s_lt_retainedMesh hm i.castSucc))
  unfold retainedPiece
  rw [retainedInterp_at_left hm v i]
  simp only [retainedNormalizedNodes, retainedNode_first (hN := hN), smul_smul]
  rw [mul_inv_cancel₀ hpos.ne', one_smul]

/-- At the right breakpoint of `I_ι` the piece equals the inner integral. -/
theorem retainedPiece_right (i : Fin M) :
    retainedPiece hN s x v i (x i.succ) = retainedInnerIntegral hN x v (x i.succ) := by
  have hpos : 0 < Real.sinh (x i.succ - s) :=
    Real.sinh_pos_iff.mpr (sub_pos.mpr (s_lt_retainedMesh hm i.succ))
  unfold retainedPiece
  rw [retainedInterp_at_right hm v i]
  simp only [retainedNormalizedNodes, retainedNode_last (hN := hN), smul_smul]
  rw [mul_inv_cancel₀ hpos.ne', one_smul]

/-- **The correction equals its piece on each closed subinterval** (`eq:picard-correction-map`):
for `u ∈ I_ι = [x_ι, x_{ι+1}]`, `(𝒰 f)(u) = ω_u ℐ_{J,I_ι}[g](u)`. -/
theorem retainedCorrection_on_panel (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedCorrection hN s x v u = retainedPiece hN s x v i u := by
  unfold retainedCorrection
  rw [piecewisePrimitive_on_panel x hm.strictMono.monotone _ i hu]
  have hpre : primitivePrefix x (retainedPiece hN s x v) i =
      retainedInnerIntegral hN x v (x i.castSucc) := by
    unfold primitivePrefix
    have hterm : ∀ k : Fin M, (if k < i then
        retainedPiece hN s x v k (x k.succ) - retainedPiece hN s x v k (x k.castSucc) else 0) =
        (if k < i then retainedInnerIntegral hN x v (x k.succ) -
          retainedInnerIntegral hN x v (x k.castSucc) else 0) := by
      intro k
      by_cases hk : k < i
      · simp only [hk, ↓reduceIte, retainedPiece_left hm v, retainedPiece_right hm v]
      · simp [hk]
    simp only [hterm]
    rw [retained_sum_ite_lt_succ_sub (fun j => retainedInnerIntegral hN x v (x j)) i,
      retainedInnerIntegral_of_le hm v le_rfl, sub_zero]
  rw [hpre, retainedPiece_left hm v i]
  abel

/-- The correction vanishes on the startup interval. -/
theorem retainedCorrection_of_le_startup {u : ℝ} (hu : u ≤ x 0) :
    retainedCorrection hN s x v u = 0 :=
  piecewisePrimitive_of_le x hm.strictMono.monotone _ hu

/-- The correction is the inner integral at each breakpoint (`Z^{[k+1]} = Z^E + ∫ ℐ_J f`). -/
theorem retainedCorrection_at_left (i : Fin M) :
    retainedCorrection hN s x v (x i.castSucc) = retainedInnerIntegral hN x v (x i.castSucc) := by
  rw [retainedCorrection_on_panel hm v i ⟨le_rfl, (retainedMesh_lt hm i).le⟩, retainedPiece_left hm v]

theorem retainedCorrection_at_right (i : Fin M) :
    retainedCorrection hN s x v (x i.succ) = retainedInnerIntegral hN x v (x i.succ) := by
  rw [retainedCorrection_on_panel hm v i ⟨(retainedMesh_lt hm i).le, le_rfl⟩, retainedPiece_right hm v]

/-- Real-analytic content of the inner integral: it is the literal sum of Bochner integrals of the
Lobatto interpolants of the completed subintervals plus the partial integral on `I_ι`. -/
theorem retainedInnerIntegral_eq_integrals [CompleteSpace E] (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedInnerIntegral hN x v u =
      (∑ k : Fin M, if k < i then
        ∫ t in (x k.castSucc)..(x k.succ),
          lobattoInterpolate (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k) t else 0) +
      ∫ t in (x i.castSucc)..u,
        lobattoInterpolate (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i) t := by
  rw [retainedInnerIntegral_on_panel hm v i hu]
  simp only [primitivePrefix, integratedLobatto_eq_integral, intervalIntegral.integral_same,
    sub_zero]

omit hm in
theorem continuous_retainedPiece (i : Fin M) : Continuous (retainedPiece hN s x v i) :=
  (Real.continuous_sinh.comp (continuous_id.sub continuous_const)).smul
    (continuous_lobattoInterpolate _ _ _ _)

omit hm in
theorem continuous_retainedCorrection : Continuous (retainedCorrection hN s x v) :=
  continuous_piecewisePrimitive x _ fun i => continuous_retainedPiece (hN := hN) v i

omit hm in
theorem hasDerivAt_retainedPiece (i : Fin M) (u : ℝ) :
    HasDerivAt (retainedPiece hN s x v i) (retainedPieceDeriv hN s x v i u) u := by
  have h1 : HasDerivAt (fun y : ℝ => Real.sinh (y - s)) (Real.cosh (u - s)) u := by
    simpa using ((hasDerivAt_id u).sub_const s).sinh
  have h2 := retained_hasDerivAt_lobattoInterpolate hN (x i.castSucc) (x i.succ)
    (retainedNormalizedNodes hN s x v i) u
  have := h1.fun_smul h2
  have hfun : retainedPiece hN s x v i = fun y => Real.sinh (y - s) •
      lobattoInterpolate (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ)
        (retainedNormalizedNodes hN s x v i) y := rfl
  rw [hfun]
  simpa [retainedPieceDeriv, add_comm] using this

/-- **Derivative on a closed subinterval**, including both endpoints (from within `I_ι`). -/
theorem hasDerivWithinAt_retainedCorrection (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    HasDerivWithinAt (retainedCorrection hN s x v) (retainedPieceDeriv hN s x v i u)
      (Icc (x i.castSucc) (x i.succ)) u :=
  hasDerivWithinAt_piecewisePrimitive x hm.strictMono.monotone _ i hu
    (hasDerivAt_retainedPiece v i u)

/-- Genuine right derivative at the left breakpoint `x_ι` (the derivative of the piece `ι`). -/
theorem hasDerivWithinAt_retainedCorrection_right (i : Fin M) :
    HasDerivWithinAt (retainedCorrection hN s x v) (retainedPieceDeriv hN s x v i (x i.castSucc))
      (Ici (x i.castSucc)) (x i.castSucc) :=
  hasDerivWithinAt_piecewisePrimitive_right x hm.strictMono _ i
    (hasDerivAt_retainedPiece v i _)

/-- Genuine left derivative at the right breakpoint `x_{ι+1}` (the derivative of the piece `ι`). -/
theorem hasDerivWithinAt_retainedCorrection_left (i : Fin M) :
    HasDerivWithinAt (retainedCorrection hN s x v) (retainedPieceDeriv hN s x v i (x i.succ))
      (Iic (x i.succ)) (x i.succ) :=
  hasDerivWithinAt_piecewisePrimitive_left x hm.strictMono _ i
    (hasDerivAt_retainedPiece v i _)

/-- The left derivative of the correction at the end of the startup interval is `0`. -/
theorem hasDerivWithinAt_retainedCorrection_startup_left :
    HasDerivWithinAt (retainedCorrection hN s x v) 0 (Iic (x 0)) (x 0) := by
  apply (hasDerivWithinAt_const (x 0) (Iic (x 0)) (0 : E)).congr_of_mem
  · intro u hu
    exact retainedCorrection_of_le_startup hm v hu
  · simp

/-- Two-sided derivative of the correction at an interior point of `I_ι`. -/
theorem hasDerivAt_retainedCorrection_of_mem_Ioo (i : Fin M) {u : ℝ}
    (hu : u ∈ Ioo (x i.castSucc) (x i.succ)) :
    HasDerivAt (retainedCorrection hN s x v) (retainedPieceDeriv hN s x v i u) u :=
  hasDerivAt_piecewisePrimitive x hm.strictMono.monotone _ i hu (hasDerivAt_retainedPiece v i u)

/-- Strictly inside the startup interval the correction has derivative `0`. -/
theorem hasDerivAt_retainedCorrection_of_lt_startup {u : ℝ} (hu : u < x 0) :
    HasDerivAt (retainedCorrection hN s x v) 0 u :=
  (hasDerivAt_const u (0 : E)).congr_of_eventuallyEq (by
    filter_upwards [Iio_mem_nhds hu] with w hw
    exact retainedCorrection_of_le_startup hm v (le_of_lt hw))

/-- **Expansion** (`eq:picard-correction-expansion`): on `I_ι`, `(𝒰 f)(u) = ω_u ∑_r g_{ι,r}(f)
T_r(x_ι(u))`, the Chebyshev expansion with the DCT-I coefficients `g_{ι,r}(f)`. -/
theorem retainedCorrection_expansion (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedCorrection hN s x v u =
      Real.sinh (u - s) • chebyshevReconstruct (x i.castSucc) (x i.succ)
        (fun r => retainedCoefficient hN s x v i r) u := by
  rw [retainedCorrection_on_panel hm v i hu, retainedPiece,
    lobattoInterpolate_eq_chebyshev hN (retainedMesh_lt hm i)]
  rfl

end Structure

end SqrtDiffusion.Predictor
