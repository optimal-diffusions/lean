import SqrtDiffusion.Predictor.ChebyshevAnalytic
import SqrtDiffusion.Predictor.LebesgueConstant


/-!
# Operator bounds for the direct integrated Picard update (T4 M10)

Complex extension of the direct coarse integration operator `𝒰^int` of
`DirectIntegral.directCoarseNodalIntegral` to the Bernstein ellipses `E_ρ(I_ι)` of the dyadic
panels, and the bounds of manuscript `lem:integrated-picard`
(`eq:integrated-picard-nodal-bounds`, `eq:integrated-picard-analytic-bounds`).

Setting: `J = N + 1` Lobatto nodes per panel and `J` dyadic panels (`Mesh.lean`), nodal data
`v : Fin (N+1) → Fin (N+1) → V` (`V` a complex normed space; real vectors and matrices in the
Hilbert–Schmidt norm are covered through complexification), `B` bounding the nodal norms.

Definitions: `integratedChebyshevPolynomial` (the polynomial `K_r`, complex polynomial with real
coefficients), `directCoarseNodalIntegralC` (complex extension on the panel `ι`),
`directIntegratedChebyshevBasis` (the basis `K_{j,r}` of `eq:integrated-chebyshev-basis`),
`directCoarseNodalData` (nodal data of an analytic `f`), `directIntegratedCoefficient`
(`𝒱^{int,(ρ)}_{ι,r} f = C_* J² ρ^r c_{ι,r}(f)`).

Differences from the manuscript:
the partial integration estimate `eq:partial-integration` (`(π/2)|I|`) is not formalized, so the
real/narrow `𝒰^int` bounds carry the logarithmic Lebesgue factor `6 + 2 log N` (proved in
`LebesgueConstant`) instead of being log-free; the Chebyshev coefficient and interpolant
bounds for analytic data have explicit constants and use `C_*` as a parameter.
-/

noncomputable section
open Polynomial Set
open scoped BigOperators

namespace SqrtDiffusion.Predictor

section Complexified

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The integrated Chebyshev basis function `K_r(u) = ∫_a^u T_r(x(u')) du'` of the panel `[a, b]`
(`x` the panel coordinate), as a complex polynomial: the real polynomial
`basedPolynomialPrimitive a (T_r ∘ x)` with its coefficients mapped to `ℂ`. -/
def integratedChebyshevPolynomial (a b : ℝ) (r : ℕ) : Polynomial ℂ :=
  (basedPolynomialPrimitive a ((Chebyshev.T ℝ (r : ℤ)).comp (panelCoordinatePolynomial a b))).map
    (algebraMap ℝ ℂ)

/-- Complex extension of `integratedChebyshev`: `z ↦ ∑_r K_r(z) c_r`. -/
def integratedChebyshevC {N : ℕ} (a b : ℝ) (c : Fin (N + 1) → V) (z : ℂ) : V :=
  ∑ r : Fin (N + 1), (integratedChebyshevPolynomial a b r).eval z • c r

theorem integratedChebyshevPolynomial_eval_ofReal (a b : ℝ) (r : ℕ) (u : ℝ) :
    (integratedChebyshevPolynomial a b r).eval (u : ℂ) =
      (((basedPolynomialPrimitive a ((Chebyshev.T ℝ (r : ℤ)).comp
        (panelCoordinatePolynomial a b))).eval u : ℝ) : ℂ) := by
  unfold integratedChebyshevPolynomial
  rw [eval_map]
  exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) u

/-- The complex extension agrees with `integratedChebyshev` on real arguments. -/
theorem integratedChebyshevC_ofReal {N : ℕ} (a b : ℝ) (c : Fin (N + 1) → V) (u : ℝ) :
    integratedChebyshevC a b c (u : ℂ) = integratedChebyshev a b c u := by
  unfold integratedChebyshevC integratedChebyshev
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integratedChebyshevPolynomial_eval_ofReal, Complex.coe_smul]

theorem integratedChebyshevPolynomial_derivative_eval (a b : ℝ) (r : ℕ) (z : ℂ) :
    (integratedChebyshevPolynomial a b r).derivative.eval z =
      (Chebyshev.T ℂ (r : ℤ)).eval (panelCoordinateC a b z) := by
  unfold integratedChebyshevPolynomial
  rw [derivative_map, derivative_basedPolynomialPrimitive, Polynomial.map_comp,
    Chebyshev.map_T, eval_comp]
  congr 1
  simp [panelCoordinatePolynomial, panelCoordinateC]
  ring

theorem hasDerivAt_integratedChebyshevC {N : ℕ} (a b : ℝ) (c : Fin (N + 1) → V) (z : ℂ) :
    HasDerivAt (integratedChebyshevC a b c) (chebyshevReconstructC a b c z) z := by
  unfold integratedChebyshevC chebyshevReconstructC
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun (r : Fin (N + 1)) _ =>
    ((integratedChebyshevPolynomial a b r).hasDerivAt z).smul_const (c r)) using 1
  simp only [integratedChebyshevPolynomial_derivative_eval]


/-- The complex extension to `z ∈ E_ρ(I_ι)` of the direct coarse correction on the panel `I_ι`
(`ι`-th dyadic panel): the real prefix of the completed panels `∑_{j < ι} ∫_{I_j} ℐ_J f`, plus the
polynomial primitive `∫_{inf I_ι}^z ℐ_{J,I_ι} f` of the Chebyshev expansion of the interpolant
with coefficients `c_{ι,r}(f)`. It is path independent because the integrand is a polynomial. -/
def directCoarseNodalIntegralC {N : ℕ} (hN : 0 < N) (s h : ℝ)
    (v : Fin (N + 1) → Fin (N + 1) → V) (ι : Fin (N + 1)) (z : ℂ) : V :=
  directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v ι +
    integratedChebyshevC (directCoarseEndpoint (N + 1) s h ι.castSucc)
      (directCoarseEndpoint (N + 1) s h ι.succ) (lobattoChebyshevCoefficient N (v ι)) z

/-- On the real panel `I_ι` the complex extension is the existing real correction. -/
theorem directCoarseNodalIntegralC_ofReal {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin (N + 1) → Fin (N + 1) → V) (ι : Fin (N + 1)) {u : ℝ}
    (hu : u ∈ directCoarsePanel (N + 1) s h ι) :
    directCoarseNodalIntegralC hN s h v ι (u : ℂ) =
      directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u := by
  rw [directCoarseNodalIntegral_on_panel_dct hN s hh v ι hu, directCoarseNodalIntegralC,
    integratedChebyshevC_ofReal]

/-- The complex extension is complex differentiable, with derivative the complex extension
`lobattoInterpolateC` of the interpolant on `I_ι`. -/
theorem hasDerivAt_directCoarseNodalIntegralC {N : ℕ} (hN : 0 < N) (s h : ℝ)
    (v : Fin (N + 1) → Fin (N + 1) → V) (ι : Fin (N + 1)) (z : ℂ) :
    HasDerivAt (directCoarseNodalIntegralC hN s h v ι)
      (lobattoInterpolateC N (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) (v ι) z) z := by
  unfold directCoarseNodalIntegralC lobattoInterpolateC
  exact (hasDerivAt_integratedChebyshevC _ _ _ z).const_add _

end Complexified

/-! ### Real bounds for the direct coarse integral -/

section RealBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the interpolant is bounded by `D` on `[a, b]`, its primitive based at `a` is bounded by
`D (u - a)`. -/
theorem norm_integratedLobatto_le_of_bound {N : ℕ} (hN : 0 < N) {a b u D : ℝ} (hab : a < b)
    (v : Fin (N + 1) → E)
    (hD : ∀ x ∈ Icc a b, ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v x‖ ≤ D)
    (hu : u ∈ Icc a b) :
    ‖integratedLobatto (by omega : 2 ≤ N + 1) a b v u‖ ≤ D * (u - a) := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := integratedLobatto (by omega : 2 ≤ N + 1) a b v)
    (f' := lobattoInterpolate (by omega : 2 ≤ N + 1) a b v) (C := D) (x := a) (y := u)
    (fun x _ => (hasDerivAt_integratedLobatto _ a b v x).hasDerivWithinAt)
    hD ⟨le_rfl, hab.le⟩ hu
  rw [integratedLobatto_self, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1)] at h
  exact h

/-- `‖∫_a^u ℐ v‖ ≤ (6 + 2 log N) ‖v‖ (u - a)` on the panel: the real nodal bound with the
logarithmic Lebesgue constant. -/
theorem norm_integratedLobatto_le_log {N : ℕ} (hN : 0 < N) {a b u : ℝ} (hab : a < b)
    (hu : u ∈ Icc a b) (v : Fin (N + 1) → E) :
    ‖integratedLobatto (by omega : 2 ≤ N + 1) a b v u‖ ≤
      (6 + 2 * Real.log N) * ‖v‖ * (u - a) :=
  norm_integratedLobatto_le_of_bound hN hab v (fun _ hx => norm_lobattoInterpolate_le_log hN hab hx v) hu

theorem sum_ite_lt_two_pow (N : ℕ) (i : Fin (N + 1)) :
    ∑ k : Fin (N + 1), (if k < i then (2 : ℝ) ^ (k : ℕ) else 0) = 2 ^ (i : ℕ) - 1 := by
  rw [show (∑ k : Fin (N + 1), (if k < i then (2 : ℝ) ^ (k : ℕ) else 0)) =
      ∑ k : Fin (N + 1), (fun m : ℕ => if m < (i : ℕ) then (2 : ℝ) ^ m else 0) (k : ℕ) from
    Finset.sum_congr rfl fun k _ => by simp only [Fin.val_fin_lt]]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < (i : ℕ) then (2 : ℝ) ^ m else 0) (N + 1)]
  rw [← Finset.sum_filter]
  have : (Finset.range (N + 1)).filter (fun m => m < (i : ℕ)) = Finset.range i := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    have := i.isLt
    omega
  rw [this, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

/-- The completed-panel prefix is bounded by `D` times the total length `(2^i - 1) τ_0` of the
preceding panels, if the interpolants are bounded by `D` on their real panels. -/
theorem norm_directCoarseIntegralPrefix_le_of_bound {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin (N + 1) → Fin (N + 1) → E) (i : Fin (N + 1)) {D : ℝ}
    (hD : ∀ k : Fin (N + 1), k < i → ∀ x ∈ directCoarsePanel (N + 1) s h k,
      ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (directCoarseEndpoint (N + 1) s h k.castSucc)
        (directCoarseEndpoint (N + 1) s h k.succ) (v k) x‖ ≤ D) :
    ‖directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v i‖ ≤
      D * ((2 ^ (i : ℕ) - 1) * directCoarseStartup (N + 1) h) := by
  unfold directCoarseIntegralPrefix primitivePrefix
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k : Fin (N + 1), ‖(if k < i then
        directCoarsePanelPrimitive (by omega : 2 ≤ N + 1) s h v k (directCoarseEndpoint (N + 1) s h k.succ) -
        directCoarsePanelPrimitive (by omega : 2 ≤ N + 1) s h v k (directCoarseEndpoint (N + 1) s h k.castSucc)
        else 0)‖ ≤
      D * directCoarseStartup (N + 1) h * (if k < i then (2 : ℝ) ^ (k : ℕ) else 0) := by
    intro k
    by_cases hk : k < i
    · simp only [hk, ↓reduceIte, directCoarsePanelPrimitive_self, sub_zero]
      have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh k)
      have hmem : directCoarseEndpoint (N + 1) s h k.succ ∈
          Icc (directCoarseEndpoint (N + 1) s h k.castSucc) (directCoarseEndpoint (N + 1) s h k.succ) :=
        ⟨hab.le, le_rfl⟩
      have this' := norm_integratedLobatto_le_of_bound hN hab (v k) (fun x hx => hD k hk x hx) hmem
      refine this'.trans ?_
      have hd : directCoarseEndpoint (N + 1) s h k.succ - directCoarseEndpoint (N + 1) s h k.castSucc =
          2 ^ (k : ℕ) * directCoarseStartup (N + 1) h := directCoarsePanel_width (N + 1) s h k
      rw [hd]; exact le_of_eq (by ring)
    · simp [hk]
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [← Finset.mul_sum, sum_ite_lt_two_pow]
  apply le_of_eq
  ring


/-- Real nodal bound on one panel, from a bound `D` of the interpolants of the panels up to `i`. -/
theorem norm_directCoarseNodalIntegral_le_of_bound {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → E) (i : Fin (N + 1)) {D : ℝ}
    (hD : ∀ k : Fin (N + 1), k ≤ i → ∀ x ∈ directCoarsePanel (N + 1) s h k,
      ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (directCoarseEndpoint (N + 1) s h k.castSucc)
        (directCoarseEndpoint (N + 1) s h k.succ) (v k) x‖ ≤ D)
    {u : ℝ} (hu : u ∈ directCoarsePanel (N + 1) s h i) :
    ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤ D * (u - s) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD i le_rfl u hu)
  have hτ := directCoarseStartup_pos (N + 1) hh
  rw [directCoarseNodalIntegral_on_panel _ s hh v i hu]
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
  have h1 := norm_directCoarseIntegralPrefix_le_of_bound hN s hh v i
    (fun k hk x hx => hD k hk.le x hx)
  have h2 : ‖directCoarsePanelPrimitive (by omega : 2 ≤ N + 1) s h v i u‖ ≤
      D * (u - directCoarseEndpoint (N + 1) s h i.castSucc) :=
    norm_integratedLobatto_le_of_bound hN hab (v i) (fun x hx => hD i le_rfl x hx) hu
  have hleft : directCoarseEndpoint (N + 1) s h i.castSucc = s + 2 ^ (i : ℕ) * directCoarseStartup (N + 1) h := by
    simp [directCoarseEndpoint]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [hleft]
  nlinarith

/-- **Real nodal bound** (`eq:integrated-picard-nodal-bounds`, first line), with the logarithmic
Lebesgue constant: on the panel `i`, `‖(𝒰^int f)(u)‖ ≤ (6 + 2 log N) B (u - s)` if the nodal data of
the panels `0, …, i` are bounded by `B`. -/
theorem norm_directCoarseNodalIntegral_le_log_of_mem_panel {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → E) (i : Fin (N + 1)) {B : ℝ}
    (hB : ∀ k : Fin (N + 1), k ≤ i → ‖v k‖ ≤ B)
    {u : ℝ} (hu : u ∈ directCoarsePanel (N + 1) s h i) :
    ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤
      (6 + 2 * Real.log N) * B * (u - s) := by
  refine norm_directCoarseNodalIntegral_le_of_bound hN s hh v i (fun k hk x hx => ?_) hu
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh k)
  have hxm : x ∈ Icc (directCoarseEndpoint (N + 1) s h k.castSucc)
      (directCoarseEndpoint (N + 1) s h k.succ) := hx
  exact (norm_lobattoInterpolate_le_log hN hab hxm (v k)).trans
    (mul_le_mul_of_nonneg_left (hB k hk) (by
      have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
      linarith))

/-- **Real nodal bound on the whole step**: for every `u ∈ [s, s + h]`,
`‖(𝒰^int f)(u)‖ ≤ (6 + 2 log N) ‖f‖_nodes (u - s)`. The correction vanishes on the startup interval. -/
theorem norm_directCoarseNodalIntegral_le_log {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → E) {B : ℝ}
    (hB : ∀ k : Fin (N + 1), ‖v k‖ ≤ B) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤
      (6 + 2 * Real.log N) * B * (u - s) := by
  have hΛ : 0 ≤ 6 + 2 * Real.log N := by
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, by omega⟩)
  by_cases hs : u ≤ s + directCoarseStartup (N + 1) h
  · rw [directCoarseNodalIntegral_of_le_startup _ s hh v hs, norm_zero]
    have := hu.1
    have : 0 ≤ u - s := by linarith
    positivity
  · have hmem : u ∈ Icc (s + directCoarseStartup (N + 1) h) (s + h) := ⟨(not_le.mp hs).le, hu.2⟩
    rw [← iUnion_directCoarsePanel (by omega : 2 ≤ N + 1) s hh, mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact norm_directCoarseNodalIntegral_le_log_of_mem_panel hN s hh v i (fun k _ => hB k) hi

/-- **Derivative of the real correction** (`eq:integrated-picard-nodal-bounds`, derivative part):
on each closed panel the within-panel derivative exists and is the interpolant, of norm at most
`(6 + 2 log N) ‖f‖_nodes`. Both one-sided derivatives at shared endpoints are covered (apply
to the two adjacent panels). -/
theorem exists_hasDerivWithinAt_norm_le_log {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → E) (i : Fin (N + 1)) {u : ℝ}
    (hu : u ∈ directCoarsePanel (N + 1) s h i) :
    ∃ d : E, HasDerivWithinAt (directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v) d
      (directCoarsePanel (N + 1) s h i) u ∧ ‖d‖ ≤ (6 + 2 * Real.log N) * ‖v i‖ := by
  refine ⟨_, hasDerivWithinAt_directCoarseNodalIntegral _ s hh v i hu, ?_⟩
  exact norm_lobattoInterpolate_le_log hN (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i))
    hu (v i)

end RealBounds

/-! ### Geometry of the dyadic ellipses -/

/-- On the filled Bernstein ellipse of `[-1,1]`, `‖ζ‖ ≤ (ρ + 1)/2`. -/
theorem norm_le_half_add_one_of_mem_bernsteinEllipse {ρ : ℝ} {ζ : ℂ} (hζ : ζ ∈ bernsteinEllipse ρ) :
    ‖ζ‖ ≤ (ρ + 1) / 2 := by
  obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hζ
  have hinv : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1
  unfold joukowski
  rw [norm_div, Complex.norm_two]
  have := norm_add_le w w⁻¹
  linarith

theorem exists_norm_le_eq_panelPoint_of_mem_panelEllipse {a b ρ : ℝ} {z : ℂ} (hz : z ∈ panelEllipse a b ρ) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ (ρ + 1) / 2 ∧ z = ((a + b : ℝ) : ℂ) / 2 + ((b - a : ℝ) : ℂ) / 2 * ζ := by
  obtain ⟨ζ, hζ, rfl⟩ := hz
  exact ⟨ζ, norm_le_half_add_one_of_mem_bernsteinEllipse hζ, rfl⟩

/-- Distance from the left focus: `‖z - a‖ ≤ ρ (b - a)` on `E_ρ([a, b])`, `ρ ≥ 1`. -/
theorem norm_sub_left_le_of_mem_panelEllipse {a b ρ : ℝ} (hab : a < b) (hρ : 1 ≤ ρ) {z : ℂ}
    (hz : z ∈ panelEllipse a b ρ) : ‖z - (a : ℂ)‖ ≤ ρ * (b - a) := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_norm_le_eq_panelPoint_of_mem_panelEllipse hz
  have : ((a + b : ℝ) : ℂ) / 2 + ((b - a : ℝ) : ℂ) / 2 * ζ - (a : ℂ) =
      ((b - a : ℝ) : ℂ) / 2 * (1 + ζ) := by push_cast; ring
  rw [this, norm_mul, norm_div, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hab)]
  have h1 : ‖1 + ζ‖ ≤ 1 + (ρ + 1) / 2 := (norm_add_le _ _).trans (by simpa using hζ)
  have h0 : 0 < b - a := sub_pos.mpr hab
  calc (b - a) / 2 * ‖1 + ζ‖ ≤ (b - a) / 2 * (1 + (ρ + 1) / 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ρ * (b - a) := by nlinarith

/-- Distance from `s` for the dyadic panels `[s + w, s + 2w]`: `(3/4) w ≤ ‖z - s‖` on `E_ρ`,
`1 ≤ ρ ≤ 2`. -/
theorem norm_sub_start_ge_of_mem_panelEllipse {s w a b ρ : ℝ} (hw : 0 < w) (ha : a = s + w)
    (hb : b = s + 2 * w) (hρ : ρ ≤ 2) {z : ℂ} (hz : z ∈ panelEllipse a b ρ) :
    (3 / 4) * w ≤ ‖z - (s : ℂ)‖ := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_norm_le_eq_panelPoint_of_mem_panelEllipse hz
  subst ha hb
  have hre : (3 / 4) * w ≤ ((((s + w : ℝ) + (s + 2 * w : ℝ) : ℝ) : ℂ) / 2 +
      (((s + 2 * w : ℝ) - (s + w : ℝ) : ℝ) : ℂ) / 2 * ζ - (s : ℂ)).re := by
    have e : ((((s + w : ℝ) + (s + 2 * w : ℝ) : ℝ) : ℂ) / 2 +
      (((s + 2 * w : ℝ) - (s + w : ℝ) : ℝ) : ℂ) / 2 * ζ - (s : ℂ)) =
        ((3 * w / 2 : ℝ) : ℂ) + ((w / 2 : ℝ) : ℂ) * ζ := by push_cast; ring
    rw [e]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    have h1 := Complex.abs_re_le_norm ζ
    have h2 := (abs_le.mp h1).1
    have h3 : ‖ζ‖ ≤ 3 / 2 := by linarith
    nlinarith
  exact hre.trans (Complex.re_le_norm _)


/-! ### Complex bounds on the ellipses -/

section ComplexBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem integratedChebyshevC_left {N : ℕ} (a b : ℝ) (c : Fin (N + 1) → V) :
    integratedChebyshevC a b c (a : ℂ) = 0 := by
  rw [integratedChebyshevC_ofReal, integratedChebyshev_self]

theorem directCoarseNodalIntegralC_left {N : ℕ} (hN : 0 < N) (s h : ℝ)
    (v : Fin (N + 1) → Fin (N + 1) → V) (ι : Fin (N + 1)) :
    directCoarseNodalIntegralC hN s h v ι
        ((directCoarseEndpoint (N + 1) s h ι.castSucc : ℝ) : ℂ) =
      directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v ι := by
  rw [directCoarseNodalIntegralC, integratedChebyshevC_left, add_zero]

/-- **Mean value bound on the ellipse.** If the complex extension of the interpolant is bounded by
`C` on `E_ρ(I_ι)`, `ρ ≥ 1`, then `‖(𝒰^int f)(z)‖ ≤ ‖prefix‖ + C ρ |I_ι|`. The correction is the
polynomial primitive of the interpolant, so no path integral is needed. -/
theorem norm_directCoarseNodalIntegralC_le_of_bound {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → V) (ι : Fin (N + 1)) {ρ C : ℝ}
    (hρ : 1 ≤ ρ)
    (hE : ∀ w ∈ panelEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) ρ,
      ‖lobattoInterpolateC N (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) (v ι) w‖ ≤ C)
    {z : ℂ} (hz : z ∈ panelEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) ρ) :
    ‖directCoarseNodalIntegralC hN s h v ι z‖ ≤
      ‖directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v ι‖ +
        C * (ρ * (2 ^ (ι : ℕ) * directCoarseStartup (N + 1) h)) := by
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh ι)
  have hleft : ((directCoarseEndpoint (N + 1) s h ι.castSucc : ℝ) : ℂ) ∈
      panelEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) ρ :=
    ofReal_mem_panelEllipse hab hρ ⟨le_rfl, hab.le⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hE _ hleft)
  have hmv := (convex_panelEllipse hab hρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := directCoarseNodalIntegralC hN s h v ι)
    (f' := fun w => lobattoInterpolateC N (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) (v ι) w) (C := C)
    (x := ((directCoarseEndpoint (N + 1) s h ι.castSucc : ℝ) : ℂ)) (y := z)
    (fun w _ => (hasDerivAt_directCoarseNodalIntegralC hN s h v ι w).hasDerivWithinAt)
    hE hleft hz
  rw [directCoarseNodalIntegralC_left] at hmv
  have hd := norm_sub_left_le_of_mem_panelEllipse hab hρ hz
  rw [directCoarsePanel_width] at hd
  have : ‖directCoarseNodalIntegralC hN s h v ι z‖ ≤
      ‖directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v ι‖ +
        ‖directCoarseNodalIntegralC hN s h v ι z -
          directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v ι‖ := by
    calc _ = ‖directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v ι +
          (directCoarseNodalIntegralC hN s h v ι z -
          directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v ι)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  refine this.trans (add_le_add le_rfl (hmv.trans ?_))
  exact mul_le_mul_of_nonneg_left hd hC0


theorem directCoarseEndpoint_castSucc_eq (N : ℕ) (s h : ℝ) (ι : Fin (N + 1)) :
    directCoarseEndpoint (N + 1) s h ι.castSucc = s + 2 ^ (ι : ℕ) * directCoarseStartup (N + 1) h := by
  simp [directCoarseEndpoint]

theorem directCoarseEndpoint_succ_eq (N : ℕ) (s h : ℝ) (ι : Fin (N + 1)) :
    directCoarseEndpoint (N + 1) s h ι.succ =
      s + 2 * (2 ^ (ι : ℕ) * directCoarseStartup (N + 1) h) := by
  simp only [directCoarseEndpoint, Fin.val_succ, pow_succ]
  ring

/-- **Pointwise bound on the ellipse.** If the complex extensions of the interpolants of the panels
`0, …, ι` are bounded by `D` on their ellipses `E_ρ(I_j)`, `1 ≤ ρ ≤ 2`, then for `z ∈ E_ρ(I_ι)`
`‖(𝒰^int f)(z)‖ ≤ 4 D ‖z - s‖`. -/
theorem norm_directCoarseNodalIntegralC_le_mul_norm_sub {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → V) (ι : Fin (N + 1)) {ρ D : ℝ}
    (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hD : ∀ j : Fin (N + 1), j ≤ ι →
      ∀ w ∈ panelEllipse (directCoarseEndpoint (N + 1) s h j.castSucc)
        (directCoarseEndpoint (N + 1) s h j.succ) ρ,
      ‖lobattoInterpolateC N (directCoarseEndpoint (N + 1) s h j.castSucc)
        (directCoarseEndpoint (N + 1) s h j.succ) (v j) w‖ ≤ D)
    {z : ℂ} (hz : z ∈ panelEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) ρ) :
    ‖directCoarseNodalIntegralC hN s h v ι z‖ ≤ 4 * D * ‖z - (s : ℂ)‖ := by
  have hτ := directCoarseStartup_pos (N + 1) hh
  have hD0 : 0 ≤ D := by
    have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh ι)
    exact (norm_nonneg _).trans (hD ι le_rfl _ (ofReal_mem_panelEllipse hab hρ1 ⟨le_rfl, hab.le⟩))
  have hpre := norm_directCoarseIntegralPrefix_le_of_bound hN s hh v ι (D := D)
    (fun k hk x hx => by
      have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh k)
      have := hD k hk.le (x : ℂ) (ofReal_mem_panelEllipse hab hρ1 hx)
      rwa [lobattoInterpolateC_ofReal hN hab] at this)
  have hmain := norm_directCoarseNodalIntegralC_le_of_bound hN s hh v ι hρ1 (hD ι le_rfl) hz
  set w : ℝ := 2 ^ (ι : ℕ) * directCoarseStartup (N + 1) h with hw
  have hw0 : 0 < w := by positivity
  have hlow := norm_sub_start_ge_of_mem_panelEllipse (s := s) (w := w) hw0
    (by rw [directCoarseEndpoint_castSucc_eq]) (by rw [directCoarseEndpoint_succ_eq]) hρ2 hz
  have h2 : (2 : ℝ) ^ (ι : ℕ) - 1 ≤ 2 ^ (ι : ℕ) := by linarith
  have hp : 0 ≤ (2 : ℝ) ^ (ι : ℕ) - 1 := by
    have := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := (ι : ℕ))
    linarith
  calc ‖directCoarseNodalIntegralC hN s h v ι z‖
      ≤ D * ((2 ^ (ι : ℕ) - 1) * directCoarseStartup (N + 1) h) + D * (ρ * w) :=
        hmain.trans (by
          have := hpre
          linarith)
    _ ≤ D * w + D * (2 * w) := by
        have h3 : (2 ^ (ι : ℕ) - 1) * directCoarseStartup (N + 1) h ≤ w := by
          rw [hw]; exact mul_le_mul_of_nonneg_right h2 hτ.le
        exact add_le_add (mul_le_mul_of_nonneg_left h3 hD0)
          (mul_le_mul_of_nonneg_left (by nlinarith) hD0)
    _ = 3 * D * w := by ring
    _ ≤ 4 * D * ‖z - (s : ℂ)‖ := by nlinarith


theorem two_mul_dyadic_width_le {N : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h) (ι : Fin (N + 1)) :
    2 * (2 ^ (ι : ℕ) * directCoarseStartup (N + 1) h) ≤ h := by
  have h1 := (directCoarseEndpoint_strictMono (N + 1) s hh).monotone
    (Fin.le_last ι.succ)
  rw [directCoarseEndpoint_last, directCoarseEndpoint_succ_eq] at h1
  linarith

/-- Real part of the narrow ellipse: `ρ_J ≤ e^{c_ρ}`. -/
theorem rhoJ_le_exp_self {cρ : ℝ} (hc : 0 ≤ cρ) (N : ℕ) : rhoJ cρ (N + 1) ≤ Real.exp cρ := by
  simpa using rhoJ_pow_le_exp_of_le hc (Nat.succ_pos N) (r := 1) (Nat.succ_pos N)

/-- **Narrow-ellipse nodal bound for `𝒰^int`** (`eq:integrated-picard-nodal-bounds`, second line):
for `z ∈ E_{ρ_J}(I_ι)`, `ρ_J = 1 + c_ρ/J`, `‖(𝒰^int f)(z)‖ ≤ (6 + 2 log N)(1 + e^{2c_ρ}) B h / 2`
if the nodal data of the panels `0, …, ι` are bounded by `B`. -/
theorem norm_directCoarseNodalIntegralC_rhoJ_le_log {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → V) (ι : Fin (N + 1)) {cρ B : ℝ} (hc : 0 ≤ cρ)
    (hB : ∀ k : Fin (N + 1), k ≤ ι → ‖v k‖ ≤ B)
    {z : ℂ} (hz : z ∈ panelEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) (rhoJ cρ (N + 1))) :
    ‖directCoarseNodalIntegralC hN s h v ι z‖ ≤
      (6 + 2 * Real.log N) * B * (1 + Real.exp (2 * cρ)) * (h / 2) := by
  have hτ := directCoarseStartup_pos (N + 1) hh
  have hΛ : 0 ≤ 6 + 2 * Real.log N := by
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ι le_rfl)
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh ι)
  have hρ1 := one_le_rhoJ hc (N + 1)
  have hpre := norm_directCoarseIntegralPrefix_le_of_bound hN s hh v ι
    (D := (6 + 2 * Real.log N) * B) (fun k hk x hx => by
      have hab' := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh k)
      exact (norm_lobattoInterpolate_le_log hN hab' hx (v k)).trans
        (mul_le_mul_of_nonneg_left (hB k hk.le) hΛ))
  have hmain := norm_directCoarseNodalIntegralC_le_of_bound hN s hh v ι hρ1
    (C := Real.exp cρ * ((6 + 2 * Real.log N) * B)) (fun w hw =>
      (norm_lobattoInterpolateC_rhoJ_le_log hN hab hc hw (v ι)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB ι le_rfl) hΛ)
          (Real.exp_pos _).le)) hz
  set w : ℝ := 2 ^ (ι : ℕ) * directCoarseStartup (N + 1) h with hw
  have hw0 : 0 < w := by positivity
  have hwh : 2 * w ≤ h := two_mul_dyadic_width_le s hh ι
  have hρe := rhoJ_le_exp_self hc N
  have h2 : (2 : ℝ) ^ (ι : ℕ) - 1 ≤ 2 ^ (ι : ℕ) := by linarith
  have h3 : (2 ^ (ι : ℕ) - 1) * directCoarseStartup (N + 1) h ≤ w := by
    rw [hw]; exact mul_le_mul_of_nonneg_right h2 hτ.le
  have hΛB : 0 ≤ (6 + 2 * Real.log N) * B := mul_nonneg hΛ hB0
  have hexp : Real.exp (2 * cρ) = Real.exp cρ * Real.exp cρ := by
    rw [← Real.exp_add]; ring_nf
  calc ‖directCoarseNodalIntegralC hN s h v ι z‖
      ≤ (6 + 2 * Real.log N) * B * ((2 ^ (ι : ℕ) - 1) * directCoarseStartup (N + 1) h) +
        Real.exp cρ * ((6 + 2 * Real.log N) * B) * (rhoJ cρ (N + 1) * w) :=
        hmain.trans (add_le_add hpre le_rfl)
    _ ≤ (6 + 2 * Real.log N) * B * w +
        Real.exp cρ * ((6 + 2 * Real.log N) * B) * (Real.exp cρ * w) := by
        refine add_le_add (mul_le_mul_of_nonneg_left h3 hΛB) ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρe hw0.le)
          (mul_nonneg (Real.exp_pos _).le hΛB)
    _ = (6 + 2 * Real.log N) * B * (1 + Real.exp (2 * cρ)) * w := by rw [hexp]; ring
    _ ≤ (6 + 2 * Real.log N) * B * (1 + Real.exp (2 * cρ)) * (h / 2) := by
        refine mul_le_mul_of_nonneg_left (by linarith) ?_
        have := (Real.exp_pos (2 * cρ)).le
        positivity

/-- **Derivative on the narrow ellipse** (`eq:integrated-picard-nodal-bounds`, third line): on
`E_{ρ_J}(I_ι)` the complex extension is differentiable with derivative the complex interpolant of
norm at most `e^{c_ρ} (6 + 2 log N) ‖f‖_nodes`. -/
theorem exists_hasDerivAt_directCoarseNodalIntegralC_rhoJ_le_log {N : ℕ} (hN : 0 < N) (s : ℝ)
    {h : ℝ} (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → V) (ι : Fin (N + 1)) {cρ : ℝ}
    (hc : 0 ≤ cρ) {z : ℂ} (hz : z ∈ panelEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) (rhoJ cρ (N + 1))) :
    ∃ d : V, HasDerivAt (directCoarseNodalIntegralC hN s h v ι) d z ∧
      ‖d‖ ≤ Real.exp cρ * ((6 + 2 * Real.log N) * ‖v ι‖) :=
  ⟨_, hasDerivAt_directCoarseNodalIntegralC hN s h v ι z,
    norm_lobattoInterpolateC_rhoJ_le_log hN (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh ι))
      hc hz (v ι)⟩


/-! ### Nodal data of an analytic function and the coefficient map -/

/-- The nodal data of `f : ℂ → V` on the dyadic panels of the direct coarse mesh: the value
`f(u_{ι,k})` at the `k`-th Lobatto node of the `ι`-th panel. -/
def directCoarseNodalData {N : ℕ} (hN : 0 < N) (s h : ℝ) (f : ℂ → V) :
    Fin (N + 1) → Fin (N + 1) → V :=
  fun i => lobattoNodalData hN (directCoarseEndpoint (N + 1) s h i.castSucc)
    (directCoarseEndpoint (N + 1) s h i.succ) f

/-- The coefficient map of the direct update, `𝒱^{int,(ρ)}_{ι,r} f = C_* J² ρ^r c_{ι,r}(f)`
(`eq:integrated-picard-expansion`), `J = N + 1`, `c_{ι,r}` the DCT-I coefficients of the interpolant
on the panel `I_ι`. The absolute constant `C_*` is a parameter. -/
def directIntegratedCoefficient {N : ℕ} (Cstar ρ : ℝ) (v : Fin (N + 1) → Fin (N + 1) → V)
    (ι r : Fin (N + 1)) : V :=
  (Cstar * ((N + 1 : ℕ) : ℝ) ^ 2 * ρ ^ (r : ℕ)) • lobattoChebyshevCoefficient N (v ι) r

theorem norm_directIntegratedCoefficient {N : ℕ} {Cstar ρ : ℝ} (hC : 0 ≤ Cstar) (hρ : 0 ≤ ρ)
    (v : Fin (N + 1) → Fin (N + 1) → V) (ι r : Fin (N + 1)) :
    ‖directIntegratedCoefficient Cstar ρ v ι r‖ =
      Cstar * ((N + 1 : ℕ) : ℝ) ^ 2 * (ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (v ι) r‖) := by
  unfold directIntegratedCoefficient
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  ring

/-- **Coefficient bound for arbitrary nodal data** (`eq:integrated-picard-nodal-bounds`, last line):
`‖𝒱^{int,(ρ_J)}_{ι,r} f‖ ≤ 2 C_* e^{c_ρ} J² ‖f‖_nodes`. -/
theorem norm_directIntegratedCoefficient_rhoJ_le {N : ℕ} (hN : 0 < N) {Cstar cρ B : ℝ}
    (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (v : Fin (N + 1) → Fin (N + 1) → V) (ι r : Fin (N + 1))
    (hB : ‖v ι‖ ≤ B) :
    ‖directIntegratedCoefficient Cstar (rhoJ cρ (N + 1)) v ι r‖ ≤
      2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * B := by
  rw [norm_directIntegratedCoefficient hC (zero_le_one.trans (one_le_rhoJ hc (N + 1)))]
  have h1 := rhoJ_pow_mul_norm_lobattoChebyshevCoefficient_le hN hc (v ι) r
  have h2 : 2 * Real.exp cρ * ‖v ι‖ ≤ 2 * Real.exp cρ * B :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h3 : 0 ≤ Cstar * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
  calc _ ≤ Cstar * ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * Real.exp cρ * B) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) h3
    _ = _ := by ring

section Analytic

variable [CompleteSpace V]

/-- **Coefficient bound for analytic data, any ellipse** (`eq:integrated-picard-analytic-bounds`,
second part): `‖𝒱^{int,(ρ)}_{ι,r} f‖ ≤ C_* J² · 4 M / (1 - ρ^{-2N})`. -/
theorem norm_directIntegratedCoefficient_le_of_analytic {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {Cstar ρ M : ℝ} {f : ℂ → V} (hC : 0 ≤ Cstar) (hρ : 1 < ρ) (ι r : Fin (N + 1))
    (hf : AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
      (directCoarseEndpoint (N + 1) s h ι.succ) ρ M f) :
    ‖directIntegratedCoefficient Cstar ρ (directCoarseNodalData hN s h f) ι r‖ ≤
      Cstar * ((N + 1 : ℕ) : ℝ) ^ 2 * (4 * M / (1 - (ρ ^ (2 * N))⁻¹)) := by
  rw [norm_directIntegratedCoefficient hC (by linarith)]
  exact mul_le_mul_of_nonneg_left (rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic hN
    (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh ι)) hρ hf r) (by positivity)

/-- **Coefficient bound, narrow ellipse** `ρ_J`: `‖𝒱^{int,(ρ_J)}_{ι,r} f‖ ≤ 4 C_* (1 + 1/c_ρ) J² M`. -/
theorem norm_directIntegratedCoefficient_rhoJ_le_of_analytic {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {Cstar cρ M : ℝ} {f : ℂ → V} (hC : 0 ≤ Cstar) (hc : 0 < cρ) (ι r : Fin (N + 1))
    (hf : AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
      (directCoarseEndpoint (N + 1) s h ι.succ) (rhoJ cρ (N + 1)) M f) :
    ‖directIntegratedCoefficient Cstar (rhoJ cρ (N + 1)) (directCoarseNodalData hN s h f) ι r‖ ≤
      Cstar * ((N + 1 : ℕ) : ℝ) ^ 2 * (4 * (1 + 1 / cρ) * M) := by
  rw [norm_directIntegratedCoefficient hC (zero_le_one.trans (one_le_rhoJ hc.le (N + 1)))]
  exact mul_le_mul_of_nonneg_left (rhoJ_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic
    hN (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh ι)) hc hf r) (by positivity)

/-- **Coefficient bound, fixed ellipse** `ρ ≥ 1.04` (in particular `ρ_* = 1.04`):
`‖𝒱^{int,(ρ)}_{ι,r} f‖ ≤ 54 C_* J² M`. -/
theorem norm_directIntegratedCoefficient_le_of_analytic_ge {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {Cstar ρ M : ℝ} {f : ℂ → V} (hC : 0 ≤ Cstar) (hρ : 1.04 ≤ ρ) (ι r : Fin (N + 1))
    (hf : AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
      (directCoarseEndpoint (N + 1) s h ι.succ) ρ M f) :
    ‖directIntegratedCoefficient Cstar ρ (directCoarseNodalData hN s h f) ι r‖ ≤
      Cstar * ((N + 1 : ℕ) : ℝ) ^ 2 * (54 * M) := by
  rw [norm_directIntegratedCoefficient hC (by linarith)]
  exact mul_le_mul_of_nonneg_left (rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge hN
    (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh ι)) hρ hf r) (by positivity)

/-- **`𝒰^int` for analytic data, any ellipse `1 < ρ ≤ 2`** (`eq:integrated-picard-analytic-bounds`,
first part): for `z ∈ E_ρ(I_ι)`, if `f` is analytic with bound `M` on the ellipses `E_ρ(I_j)`,
`j ≤ ι`, then `‖(𝒰^int f)(z)‖ ≤ 16 J M / (1 - ρ^{-2N}) · ‖z - s‖`. -/
theorem norm_directCoarseNodalIntegralC_le_of_analytic {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {ρ M : ℝ} {f : ℂ → V} (ι : Fin (N + 1)) (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2)
    (hf : ∀ j : Fin (N + 1), j ≤ ι →
      AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h j.castSucc)
        (directCoarseEndpoint (N + 1) s h j.succ) ρ M f)
    {z : ℂ} (hz : z ∈ panelEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) ρ) :
    ‖directCoarseNodalIntegralC hN s h (directCoarseNodalData hN s h f) ι z‖ ≤
      4 * (((N + 1 : ℕ) : ℝ) * (4 * M / (1 - (ρ ^ (2 * N))⁻¹))) * ‖z - (s : ℂ)‖ := by
  refine norm_directCoarseNodalIntegralC_le_mul_norm_sub hN s hh _ ι hρ1.le hρ2
    (D := ((N + 1 : ℕ) : ℝ) * (4 * M / (1 - (ρ ^ (2 * N))⁻¹))) (fun j hj w hw => ?_) hz
  have := norm_lobattoInterpolateC_le_of_analytic hN
    (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh j)) hρ1 (hf j hj)
    (z := w) (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hw)
  simpa [directCoarseNodalData] using this

/-- Narrow ellipse `ρ_J`, `0 < c_ρ ≤ 2`: `‖(𝒰^int f)(z)‖ ≤ 16 (1 + 1/c_ρ) J M ‖z - s‖`. -/
theorem norm_directCoarseNodalIntegralC_rhoJ_le_of_analytic {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {cρ M : ℝ} {f : ℂ → V} (ι : Fin (N + 1)) (hc : 0 < cρ) (hc2 : cρ ≤ 2)
    (hf : ∀ j : Fin (N + 1), j ≤ ι →
      AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h j.castSucc)
        (directCoarseEndpoint (N + 1) s h j.succ) (rhoJ cρ (N + 1)) M f)
    {z : ℂ} (hz : z ∈ panelEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) (rhoJ cρ (N + 1))) :
    ‖directCoarseNodalIntegralC hN s h (directCoarseNodalData hN s h f) ι z‖ ≤
      4 * (((N + 1 : ℕ) : ℝ) * (4 * (1 + 1 / cρ) * M)) * ‖z - (s : ℂ)‖ := by
  have hN1 : (1 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_pos N
  have hρ1 := one_le_rhoJ hc.le (N + 1)
  have hρ2 : rhoJ cρ (N + 1) ≤ 2 := by
    unfold rhoJ; push_cast
    have : cρ / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    linarith
  refine norm_directCoarseNodalIntegralC_le_mul_norm_sub hN s hh _ ι hρ1 hρ2
    (D := ((N + 1 : ℕ) : ℝ) * (4 * (1 + 1 / cρ) * M)) (fun j hj w hw => ?_) hz
  have := norm_lobattoInterpolateC_rhoJ_le_of_analytic hN
    (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh j)) hc (hf j hj)
    (z := w) (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hw)
  simpa [directCoarseNodalData] using this

/-- Fixed ellipse `1.04 ≤ ρ ≤ 2` (`ρ_* = 1.04`): `‖(𝒰^int f)(z)‖ ≤ 216 J M ‖z - s‖`. -/
theorem norm_directCoarseNodalIntegralC_le_of_analytic_ge {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {ρ M : ℝ} {f : ℂ → V} (ι : Fin (N + 1)) (hρ1 : 1.04 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hf : ∀ j : Fin (N + 1), j ≤ ι →
      AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h j.castSucc)
        (directCoarseEndpoint (N + 1) s h j.succ) ρ M f)
    {z : ℂ} (hz : z ∈ panelEllipse (directCoarseEndpoint (N + 1) s h ι.castSucc)
        (directCoarseEndpoint (N + 1) s h ι.succ) ρ) :
    ‖directCoarseNodalIntegralC hN s h (directCoarseNodalData hN s h f) ι z‖ ≤
      4 * (((N + 1 : ℕ) : ℝ) * (54 * M)) * ‖z - (s : ℂ)‖ := by
  refine norm_directCoarseNodalIntegralC_le_mul_norm_sub hN s hh _ ι (by linarith) hρ2
    (D := ((N + 1 : ℕ) : ℝ) * (54 * M)) (fun j hj w hw => ?_) hz
  have := norm_lobattoInterpolateC_le_of_analytic_ge hN
    (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh j)) hρ1 (hf j hj)
    (z := w) (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hw)
  simpa [directCoarseNodalData] using this

/-- **Real analytic bound** (`eq:integrated-picard-analytic-bounds` for real `u`): for `u` in the
panel `I_ι`, `‖(𝒰^int f)(u)‖ ≤ 16 J M / (1 - ρ^{-2N}) · (u - s)`. -/
theorem norm_directCoarseNodalIntegral_le_of_analytic {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {ρ M : ℝ} {f : ℂ → V} (ι : Fin (N + 1)) (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2)
    (hf : ∀ j : Fin (N + 1), j ≤ ι →
      AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h j.castSucc)
        (directCoarseEndpoint (N + 1) s h j.succ) ρ M f)
    {u : ℝ} (hu : u ∈ directCoarsePanel (N + 1) s h ι) :
    ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h (directCoarseNodalData hN s h f) u‖ ≤
      4 * (((N + 1 : ℕ) : ℝ) * (4 * M / (1 - (ρ ^ (2 * N))⁻¹))) * (u - s) := by
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh ι)
  have h1 := norm_directCoarseNodalIntegralC_le_of_analytic hN s hh ι hρ1 hρ2 hf
    (z := (u : ℂ)) (ofReal_mem_panelEllipse hab hρ1.le hu)
  rw [directCoarseNodalIntegralC_ofReal hN s hh _ ι hu, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      have := directCoarseStartup_pos (N + 1) hh
      have := hu.1
      rw [directCoarseEndpoint_castSucc_eq] at this
      have : (0 : ℝ) ≤ 2 ^ (ι : ℕ) * directCoarseStartup (N + 1) h := by positivity
      linarith)] at h1
  exact h1

end Analytic


end ComplexBounds

/-! ### The integrated basis `K_{j,r}` and the decomposition of the correction -/

section Basis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The integrated Chebyshev basis functions `K_{j,r}` of `eq:integrated-chebyshev-basis`, on the
ellipse over `I_ι`: `K_{j,r}(z) = ∫_{I_j} T_r(x_j(u')) du'` for `j < ι` (a constant, the value of
the polynomial `integratedChebyshevPolynomial` at the right endpoint of `I_j`),
`K_{ι,r}(z) = ∫_{inf I_ι}^z T_r(x_ι(u')) du'` and `K_{j,r} = 0` for `j > ι`. -/
def directIntegratedChebyshevBasis (N : ℕ) (s h : ℝ) (ι j r : Fin (N + 1)) (z : ℂ) : ℂ :=
  if j < ι then
    (integratedChebyshevPolynomial (directCoarseEndpoint (N + 1) s h j.castSucc)
      (directCoarseEndpoint (N + 1) s h j.succ) r).eval
      ((directCoarseEndpoint (N + 1) s h j.succ : ℝ) : ℂ)
  else if j = ι then
    (integratedChebyshevPolynomial (directCoarseEndpoint (N + 1) s h j.castSucc)
      (directCoarseEndpoint (N + 1) s h j.succ) r).eval z
  else 0

/-- **Decomposition of the correction** (`Z^{[k+1]} - Z^E = ∑_{j,r} K_{j,r} c_{j,r}` of the
posterior hull lemma): for `z ∈ ℂ` and any panel `ι`,
`(𝒰^int f)(z) = ∑_{j,r} K_{j,r}(z) c_{j,r}(f)`. -/
theorem directCoarseNodalIntegralC_eq_sum {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin (N + 1) → Fin (N + 1) → V) (ι : Fin (N + 1)) (z : ℂ) :
    directCoarseNodalIntegralC hN s h v ι z =
      ∑ j : Fin (N + 1), ∑ r : Fin (N + 1),
        directIntegratedChebyshevBasis N s h ι j r z • lobattoChebyshevCoefficient N (v j) r := by
  have hsplit : ∀ j : Fin (N + 1), ∑ r : Fin (N + 1),
      directIntegratedChebyshevBasis N s h ι j r z • lobattoChebyshevCoefficient N (v j) r =
      (if j < ι then ∑ r : Fin (N + 1),
        (integratedChebyshevPolynomial (directCoarseEndpoint (N + 1) s h j.castSucc)
          (directCoarseEndpoint (N + 1) s h j.succ) r).eval
          ((directCoarseEndpoint (N + 1) s h j.succ : ℝ) : ℂ) • lobattoChebyshevCoefficient N (v j) r
        else 0) +
      (if j = ι then ∑ r : Fin (N + 1),
        (integratedChebyshevPolynomial (directCoarseEndpoint (N + 1) s h j.castSucc)
          (directCoarseEndpoint (N + 1) s h j.succ) r).eval z •
          lobattoChebyshevCoefficient N (v j) r else 0) := by
    intro j
    rcases lt_trichotomy j ι with h1 | h2 | h3
    · simp only [directIntegratedChebyshevBasis, h1, ne_of_lt h1, ↓reduceIte, add_zero]
    · subst h2
      simp only [directIntegratedChebyshevBasis, lt_irrefl, ↓reduceIte, zero_add]
    · simp [directIntegratedChebyshevBasis, not_lt_of_gt h3, ne_of_gt h3]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ ι]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [directCoarseNodalIntegralC]
  congr 1
  unfold directCoarseIntegralPrefix primitivePrefix
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j < ι
  · simp only [hj, ↓reduceIte, directCoarsePanelPrimitive_self, sub_zero]
    have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh j)
    change integratedLobatto (by omega : 2 ≤ N + 1) _ _ (v j) _ = _
    rw [integratedLobatto_eq_integratedChebyshev hN hab]
    unfold integratedChebyshev
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integratedChebyshevPolynomial_eval_ofReal, Complex.coe_smul]
  · simp [hj]

end Basis

end SqrtDiffusion.Predictor
