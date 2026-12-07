import SqrtDiffusion.Predictor.ChebyshevDerivativeEllipse
import SqrtDiffusion.Predictor.DirectUpdate

/-!
# The single-panel complex fine integral and its analytic bounds (T4 / F1)

For the direct exact-score fine step (manuscript `sec:single-panel-fine`,
`eq:single-panel-fine-update`) the correction is the integral from `s` of the interpolant
`ℐ_{J,I} f` on the single interval `I = [s, s + h]` with `J = N + 1` Chebyshev-Lobatto nodes
(no startup interval, no earlier panels).  This module

* defines the complex extension `directFineNodalIntegralC` of the stored real operator
  `directFineNodalIntegral` (the polynomial primitive of the Chebyshev expansion of the
  interpolant), proves that it agrees with the stored real operator at every real argument
  (the real operator is a polynomial, so there is no clamping), that it is complex
  differentiable with derivative the complex Lobatto interpolant, and that it is additive,
  subtractive and commutes with real linear maps of the data;
* proves the analytic operator bounds on a Bernstein ellipse `E_ρ([s, s + h])`:
  `‖𝒰 f (u)‖ ≤ C J M ‖u - s‖` (no factor `ρ`), the bounds on the interpolant and its
  derivative (`≤ 108 J³ M / h`, from the Chebyshev derivative estimate), and the extra
  factors when the nodal datum at `s` vanishes: `‖ℐ f (u)‖ ≤ 108 J³ M ‖u - s‖ / h` and
  `‖𝒰 f (u)‖ ≤ 108 J³ M ‖u - s‖² / h` (`eq:single-panel-interpolation-bounds` and the
  paragraph after it in the proof of `lem:single-panel-fine`).

Data take values in a complex normed space `V`; real vectors are handled through a real linear
map into `V` (for `ℝ^d`, the complexification).
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

section Operator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The complex extension to `u ∈ ℂ` of the stored direct fine correction
`directFineNodalIntegral`: `u ↦ ∑_r K_r(u) c_r`, where `K_r` is the polynomial primitive based at
`s` of `T_r` in the coordinate of `[s, s + h]` and `c_r` are the DCT-I coefficients of the nodal
data `v` (`N + 1` Lobatto nodes). -/
def directFineNodalIntegralC {N : ℕ} (s h : ℝ) (v : Fin (N + 1) → V) (u : ℂ) : V :=
  integratedChebyshevC s (s + h) (lobattoChebyshevCoefficient N v) u

/-- On every real argument the complex extension is the stored real fine correction. -/
theorem directFineNodalIntegralC_ofReal {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin (N + 1) → V) (u : ℝ) :
    directFineNodalIntegralC s h v (u : ℂ) =
      directFineNodalIntegral (by omega : 2 ≤ N + 1) s h v u := by
  unfold directFineNodalIntegralC directFineNodalIntegral
  rw [integratedChebyshevC_ofReal,
    integratedLobatto_eq_integratedChebyshev hN (by linarith : s < s + h)]

@[simp]
theorem directFineNodalIntegralC_self {N : ℕ} (s h : ℝ) (v : Fin (N + 1) → V) :
    directFineNodalIntegralC s h v (s : ℂ) = 0 :=
  integratedChebyshevC_left _ _ _

/-- The complex extension is complex differentiable, with derivative the complex extension
`lobattoInterpolateC` of the interpolant on `[s, s + h]`. -/
theorem hasDerivAt_directFineNodalIntegralC {N : ℕ} (s h : ℝ) (v : Fin (N + 1) → V) (z : ℂ) :
    HasDerivAt (directFineNodalIntegralC s h v) (lobattoInterpolateC N s (s + h) v z) z :=
  hasDerivAt_integratedChebyshevC _ _ _ z

theorem differentiable_directFineNodalIntegralC {N : ℕ} (s h : ℝ) (v : Fin (N + 1) → V) :
    Differentiable ℂ (directFineNodalIntegralC s h v) :=
  fun z => (hasDerivAt_directFineNodalIntegralC s h v z).differentiableAt

theorem directFineNodalIntegralC_add {N : ℕ} (s h : ℝ) (v w : Fin (N + 1) → V) (z : ℂ) :
    directFineNodalIntegralC s h (v + w) z =
      directFineNodalIntegralC s h v z + directFineNodalIntegralC s h w z := by
  unfold directFineNodalIntegralC integratedChebyshevC
  rw [lobattoChebyshevCoefficient_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by simp [smul_add]

theorem directFineNodalIntegralC_sub {N : ℕ} (s h : ℝ) (v w : Fin (N + 1) → V) (z : ℂ) :
    directFineNodalIntegralC s h (v - w) z =
      directFineNodalIntegralC s h v z - directFineNodalIntegralC s h w z := by
  unfold directFineNodalIntegralC integratedChebyshevC
  have : lobattoChebyshevCoefficient N (v - w) =
      lobattoChebyshevCoefficient N v - lobattoChebyshevCoefficient N w :=
    (lobattoChebyshevCoefficientLinear N).map_sub v w
  rw [this, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by simp [smul_sub]

/-- Real linear maps of the data commute with the complex fine correction at real arguments. -/
theorem directFineNodalIntegralC_map_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (emb : E →ₗ[ℝ] V) {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin (N + 1) → E) (u : ℝ) :
    directFineNodalIntegralC s h (fun j => emb (v j)) (u : ℂ) =
      emb (directFineNodalIntegral (by omega : 2 ≤ N + 1) s h v u) := by
  rw [directFineNodalIntegralC_ofReal hN s hh]
  simp [directFineNodalIntegral, integratedLobatto, map_sum, map_smul]

variable {J : ℕ}

/-- The same operator, indexed by the number `J` of nodes (as in `directFineNodalIntegral hJ`). -/
def fineNodalIntegralC (_hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → V) (u : ℂ) : V :=
  directFineNodalIntegralC (N := J - 1) s h (fun j => v (Fin.cast (by omega) j)) u

/-- The complex extension of the Lobatto interpolant of `J` nodes on `[s, s + h]`. -/
def fineInterpolantC (_hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → V) (u : ℂ) : V :=
  lobattoInterpolateC (J - 1) s (s + h) (fun j => v (Fin.cast (by omega) j)) u

/-- **Agreement with the stored fine correction** at every real argument. -/
theorem fineNodalIntegralC_real (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin J → V) (t : ℝ) :
    fineNodalIntegralC hJ s h v (t : ℂ) = directFineNodalIntegral hJ s h v t := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  simpa only [fineNodalIntegralC, Nat.add_sub_cancel, Fin.cast_eq_self] using
    directFineNodalIntegralC_ofReal (by omega : 0 < N) s hh v t

/-- On the real interval the complex interpolant is the stored real one. -/
theorem fineInterpolantC_real (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin J → V) (t : ℝ) :
    fineInterpolantC hJ s h v (t : ℂ) = lobattoInterpolate hJ s (s + h) v t := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  exact lobattoInterpolateC_ofReal (by omega : 0 < N) (by linarith : s < s + h) v t

@[simp]
theorem fineNodalIntegralC_self (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → V) :
    fineNodalIntegralC hJ s h v (s : ℂ) = 0 :=
  directFineNodalIntegralC_self _ _ _

/-- The derivative of the complex fine correction is the complex interpolant. -/
theorem hasDerivAt_fineNodalIntegralC (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → V) (z : ℂ) :
    HasDerivAt (fineNodalIntegralC hJ s h v) (fineInterpolantC hJ s h v z) z :=
  hasDerivAt_directFineNodalIntegralC s h _ z

theorem differentiable_fineNodalIntegralC (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → V) :
    Differentiable ℂ (fineNodalIntegralC hJ s h v) :=
  differentiable_directFineNodalIntegralC s h _

theorem fineNodalIntegralC_sub (hJ : 2 ≤ J) (s h : ℝ) (v w : Fin J → V) (z : ℂ) :
    fineNodalIntegralC hJ s h (v - w) z =
      fineNodalIntegralC hJ s h v z - fineNodalIntegralC hJ s h w z :=
  directFineNodalIntegralC_sub s h _ _ z

theorem fineNodalIntegralC_add (hJ : 2 ≤ J) (s h : ℝ) (v w : Fin J → V) (z : ℂ) :
    fineNodalIntegralC hJ s h (v + w) z =
      fineNodalIntegralC hJ s h v z + fineNodalIntegralC hJ s h w z :=
  directFineNodalIntegralC_add s h _ _ z

/-- Real linear maps of the data commute with the complex fine correction at real arguments. -/
theorem fineNodalIntegralC_map_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (emb : E →ₗ[ℝ] V) (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (v : Fin J → E) (t : ℝ) :
    fineNodalIntegralC hJ s h (fun j => emb (v j)) (t : ℂ) =
      emb (directFineNodalIntegral hJ s h v t) := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  exact directFineNodalIntegralC_map_ofReal emb (by omega : 0 < N) s hh v t

end Operator

/-! ### Mean value bounds on the ellipse of the single panel -/

section MeanValue

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A derivative bound `‖F'‖ ≤ D` on the convex ellipse `E_ρ([a, b])` and `F(a) = 0` give
`‖F z‖ ≤ D ‖z - a‖` there. -/
theorem norm_le_of_derivative_bound_panelEllipse {a b ρ D : ℝ} (hab : a < b) (hρ : 1 ≤ ρ)
    {F F' : ℂ → V} (hd : ∀ w ∈ panelEllipse a b ρ, HasDerivAt F (F' w) w)
    (hD : ∀ w ∈ panelEllipse a b ρ, ‖F' w‖ ≤ D) (h0 : F (a : ℂ) = 0) {z : ℂ}
    (hz : z ∈ panelEllipse a b ρ) : ‖F z‖ ≤ D * ‖z - (a : ℂ)‖ := by
  have hleft : (a : ℂ) ∈ panelEllipse a b ρ := ofReal_mem_panelEllipse hab hρ ⟨le_rfl, hab.le⟩
  have hmv := (convex_panelEllipse hab hρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := F') (C := D) (x := (a : ℂ)) (y := z)
    (fun w hw => (hd w hw).hasDerivWithinAt) hD hleft hz
  rwa [h0, sub_zero] at hmv

/-- **Quadratic mean value bound.** If `‖F'(w)‖ ≤ D ‖w - a‖` on the convex ellipse `E_ρ([a, b])`
and `F(a) = 0`, then `‖F z‖ ≤ D ‖z - a‖²` there (the bound on the segment from `a` to `z`). -/
theorem norm_le_of_derivative_bound_panelEllipse_sq {a b ρ D : ℝ} (hab : a < b) (hρ : 1 ≤ ρ)
    (hD0 : 0 ≤ D) {F F' : ℂ → V} (hd : ∀ w ∈ panelEllipse a b ρ, HasDerivAt F (F' w) w)
    (hD : ∀ w ∈ panelEllipse a b ρ, ‖F' w‖ ≤ D * ‖w - (a : ℂ)‖) (h0 : F (a : ℂ) = 0) {z : ℂ}
    (hz : z ∈ panelEllipse a b ρ) : ‖F z‖ ≤ D * ‖z - (a : ℂ)‖ ^ 2 := by
  have hleft : (a : ℂ) ∈ panelEllipse a b ρ := ofReal_mem_panelEllipse hab hρ ⟨le_rfl, hab.le⟩
  have hseg : segment ℝ (a : ℂ) z ⊆ panelEllipse a b ρ :=
    (convex_panelEllipse hab hρ).segment_subset hleft hz
  have hmv := (convex_segment (a : ℂ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := F') (C := D * ‖z - (a : ℂ)‖) (x := (a : ℂ)) (y := z)
    (fun w hw => (hd w (hseg hw)).hasDerivWithinAt) (fun w hw => ?_)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  · rw [h0, sub_zero] at hmv
    calc ‖F z‖ ≤ D * ‖z - (a : ℂ)‖ * ‖z - (a : ℂ)‖ := hmv
      _ = _ := by ring
  · refine (hD w (hseg hw)).trans (mul_le_mul_of_nonneg_left ?_ hD0)
    rw [segment_eq_image'] at hw
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hw
    have : (a : ℂ) + θ • (z - (a : ℂ)) - (a : ℂ) = θ • (z - (a : ℂ)) := by abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ1

/-- `M ≥ 0` for a function analytic on `E_ρ` with boundary bound `M`, `ρ > 1`. -/
theorem AnalyticOnBernsteinEllipse.bound_nonneg {a b ρ M : ℝ} {f : ℂ → V} (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse a b ρ M f) : 0 ≤ M := by
  obtain ⟨_, _, _, _, hM⟩ := hf
  have := (norm_nonneg _).trans (norm_chebyshevEllipseCoeff_le hρ hM 0)
  simpa using this

/-- The interpolant of analytic nodal data vanishes at `s` when `f(s) = 0` (`s` is the first
Lobatto node of `[s, s + h]`). -/
theorem lobattoInterpolateC_left_eq_zero {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {f : ℂ → V} (hf0 : f (s : ℂ) = 0) :
    lobattoInterpolateC N s (s + h) (lobattoNodalData hN s (s + h) f) (s : ℂ) = 0 := by
  have hab : s < s + h := by linarith
  rw [lobattoInterpolateC_ofReal hN hab]
  have h0 := lobattoInterpolate_at_node (by omega : 2 ≤ N + 1) hab
    (lobattoNodalData hN s (s + h) f) ⟨0, by omega⟩
  rw [lobattoNode_first] at h0
  rw [h0]
  simp only [lobattoNodalData, lobattoNode_first]
  exact hf0

end MeanValue

/-! ### Analytic bounds for the single panel (core statements, `N + 1` nodes) -/

section Analytic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- **Fixed ellipse `ρ ≥ 1.04`** (`ρ_* = 1.04`), nodal data of an analytic function:
`‖𝒰 f (u)‖ ≤ 54 J M ‖u - s‖` on `E_ρ([s, s + h])`, `J = N + 1`. No factor `ρ` and no earlier
panels: this is the single-panel counterpart of the coarse `216 J M ‖u - s‖`. -/
theorem norm_directFineNodalIntegralC_le_of_analytic_ge {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {ρ M : ℝ} {f : ℂ → V} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖directFineNodalIntegralC s h (lobattoNodalData hN s (s + h) f) u‖ ≤
      ((N + 1 : ℕ) : ℝ) * (54 * M) * ‖u - (s : ℂ)‖ := by
  have hab : s < s + h := by linarith
  exact norm_le_of_derivative_bound_panelEllipse hab (by linarith)
    (F := directFineNodalIntegralC s h (lobattoNodalData hN s (s + h) f))
    (F' := lobattoInterpolateC N s (s + h) (lobattoNodalData hN s (s + h) f))
    (fun w _ => hasDerivAt_directFineNodalIntegralC s h _ w)
    (fun w hw => by
      have := norm_lobattoInterpolateC_le_of_analytic_ge hN hab hρ hf
        (z := w) (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hw)
      simpa only [Nat.cast_add, Nat.cast_one] using this) (directFineNodalIntegralC_self s h _) hu

/-- **Any ellipse `ρ > 1`**: `‖𝒰 f (u)‖ ≤ 4 J M / (1 - ρ^{-2N}) · ‖u - s‖`. -/
theorem norm_directFineNodalIntegralC_le_of_analytic {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {ρ M : ℝ} {f : ℂ → V} (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖directFineNodalIntegralC s h (lobattoNodalData hN s (s + h) f) u‖ ≤
      ((N + 1 : ℕ) : ℝ) * (4 * M / (1 - (ρ ^ (2 * N))⁻¹)) * ‖u - (s : ℂ)‖ := by
  have hab : s < s + h := by linarith
  exact norm_le_of_derivative_bound_panelEllipse hab hρ.le
    (F := directFineNodalIntegralC s h (lobattoNodalData hN s (s + h) f))
    (F' := lobattoInterpolateC N s (s + h) (lobattoNodalData hN s (s + h) f))
    (fun w _ => hasDerivAt_directFineNodalIntegralC s h _ w)
    (fun w hw => by
      have := norm_lobattoInterpolateC_le_of_analytic hN hab hρ hf
        (z := w) (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hw)
      simpa only [Nat.cast_add, Nat.cast_one] using this) (directFineNodalIntegralC_self s h _) hu

/-- **Interpolant with vanishing datum at `s`** (the extra factor `|u - s|` of the proof of
`lem:single-panel-fine`): if `f(s) = 0` and `f` is analytic on `E_ρ([s, s + h])`, `ρ ≥ 1.04`,
then `‖ℐ f (u)‖ ≤ 108 J³ M ‖u - s‖ / h` there, `J = N + 1`. -/
theorem norm_lobattoInterpolateC_le_of_analytic_ge_of_left_eq_zero {N : ℕ} (hN : 0 < N)
    (s : ℝ) {h : ℝ} (hh : 0 < h) {ρ M : ℝ} {f : ℂ → V} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f) (hf0 : f (s : ℂ) = 0) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖lobattoInterpolateC N s (s + h) (lobattoNodalData hN s (s + h) f) u‖ ≤
      (((N + 1 : ℕ) : ℝ) ^ 3 * (108 * M) / h) * ‖u - (s : ℂ)‖ := by
  have hab : s < s + h := by linarith
  have := norm_le_of_derivative_bound_panelEllipse hab (by linarith : (1 : ℝ) ≤ ρ)
    (F := lobattoInterpolateC N s (s + h) (lobattoNodalData hN s (s + h) f))
    (F' := fun w => chebyshevReconstructDerivC s (s + h)
      (lobattoChebyshevCoefficient N (lobattoNodalData hN s (s + h) f)) w)
    (fun w _ => hasDerivAt_lobattoInterpolateC N s (s + h) _ w)
    (fun w hw => by
      have := norm_lobattoInterpolateDerivC_le_of_analytic_ge hN hab hρ hf hw
      simpa using this)
    (lobattoInterpolateC_left_eq_zero hN s hh hf0) hu
  simpa using this

/-- **`𝒰` with vanishing datum at `s`** (two integrations in the proof of
`lem:single-panel-fine`): if `f(s) = 0` and `f` is analytic on `E_ρ([s, s + h])`, `ρ ≥ 1.04`,
then `‖𝒰 f (u)‖ ≤ 108 J³ M ‖u - s‖² / h` there, `J = N + 1`. -/
theorem norm_directFineNodalIntegralC_le_of_analytic_ge_of_left_eq_zero {N : ℕ} (hN : 0 < N)
    (s : ℝ) {h : ℝ} (hh : 0 < h) {ρ M : ℝ} {f : ℂ → V} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f) (hf0 : f (s : ℂ) = 0) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖directFineNodalIntegralC s h (lobattoNodalData hN s (s + h) f) u‖ ≤
      (((N + 1 : ℕ) : ℝ) ^ 3 * (108 * M) / h) * ‖u - (s : ℂ)‖ ^ 2 := by
  have hab : s < s + h := by linarith
  have hM0 : 0 ≤ M := hf.bound_nonneg (by linarith)
  exact norm_le_of_derivative_bound_panelEllipse_sq hab (by linarith) (by positivity)
    (F := directFineNodalIntegralC s h (lobattoNodalData hN s (s + h) f))
    (F' := lobattoInterpolateC N s (s + h) (lobattoNodalData hN s (s + h) f))
    (fun w _ => hasDerivAt_directFineNodalIntegralC s h _ w)
    (fun w hw => norm_lobattoInterpolateC_le_of_analytic_ge_of_left_eq_zero hN s hh hρ hf hf0 hw)
    (directFineNodalIntegralC_self s h _) hu

end Analytic

/-! ### The same bounds indexed by the number `J` of nodes, with the actual nodal match -/

section AnalyticJ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {J : ℕ}

/-- **`‖𝒰 f (u)‖ ≤ 54 J M ‖u - s‖`** on `E_ρ([s, s + h])`, `ρ ≥ 1.04` (in particular for
`ρ_* = 26/25`), for nodal data `v` matching an analytic `f` at the actual Lobatto nodes. -/
theorem norm_fineNodalIntegralC_le_of_analytic_ge (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin J → V) {f : ℂ → V} {ρ M : ℝ} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f)
    (hv : ∀ r, f ((lobattoNode J hJ s (s + h) r : ℝ) : ℂ) = v r) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖fineNodalIntegralC hJ s h v u‖ ≤ 54 * (J : ℝ) * M * ‖u - (s : ℂ)‖ := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hd : lobattoNodalData (by omega : 0 < N) s (s + h) f = v := funext hv
  have := norm_directFineNodalIntegralC_le_of_analytic_ge (by omega : 0 < N) s hh hρ hf hu
  rw [hd] at this
  exact this.trans_eq (by push_cast; ring)

/-- Any ellipse `ρ > 1`: `‖𝒰 f (u)‖ ≤ 4 J M / (1 - ρ^{-2(J-1)}) · ‖u - s‖`. -/
theorem norm_fineNodalIntegralC_le_of_analytic (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin J → V) {f : ℂ → V} {ρ M : ℝ} (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f)
    (hv : ∀ r, f ((lobattoNode J hJ s (s + h) r : ℝ) : ℂ) = v r) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖fineNodalIntegralC hJ s h v u‖ ≤
      (J : ℝ) * (4 * M / (1 - (ρ ^ (2 * (J - 1)))⁻¹)) * ‖u - (s : ℂ)‖ := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hd : lobattoNodalData (by omega : 0 < N) s (s + h) f = v := funext hv
  have := norm_directFineNodalIntegralC_le_of_analytic (by omega : 0 < N) s hh hρ hf hu
  rw [hd] at this
  have e : fineNodalIntegralC hJ s h v u = directFineNodalIntegralC s h v u := rfl
  rw [e]
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using this

/-- The complex interpolant of `J` nodes: `‖ℐ f (u)‖ ≤ 54 J M` on `E_ρ([s, s + h])`. -/
theorem norm_fineInterpolantC_le_of_analytic_ge (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin J → V) {f : ℂ → V} {ρ M : ℝ} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f)
    (hv : ∀ r, f ((lobattoNode J hJ s (s + h) r : ℝ) : ℂ) = v r) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖fineInterpolantC hJ s h v u‖ ≤ 54 * (J : ℝ) * M := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hd : lobattoNodalData (by omega : 0 < N) s (s + h) f = v := funext hv
  have := norm_lobattoInterpolateC_le_of_analytic_ge (by omega : 0 < N) (by linarith : s < s + h)
    hρ hf (z := u) (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hu)
  rw [hd] at this
  exact this.trans_eq (by push_cast; ring)

/-- **Derivative of the interpolant** (`eq:single-panel-interpolation-bounds`, second bound):
`fineInterpolantC` is complex differentiable on `E_ρ([s, s + h])` with derivative of norm at most
`108 J³ M / h`. -/
theorem exists_hasDerivAt_fineInterpolantC_norm_le_of_analytic_ge (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → V) {f : ℂ → V} {ρ M : ℝ} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f)
    (hv : ∀ r, f ((lobattoNode J hJ s (s + h) r : ℝ) : ℂ) = v r) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ∃ d : V, HasDerivAt (fineInterpolantC hJ s h v) d u ∧
      ‖d‖ ≤ (J : ℝ) ^ 3 * (108 * M) / h := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hd : lobattoNodalData (by omega : 0 < N) s (s + h) f = v := funext hv
  have hb := norm_lobattoInterpolateDerivC_le_of_analytic_ge (by omega : 0 < N)
    (by linarith : s < s + h) hρ hf hu
  rw [hd] at hb
  refine ⟨_, hasDerivAt_lobattoInterpolateC N s (s + h) v u, ?_⟩
  simpa only [add_sub_cancel_left, Nat.cast_add, Nat.cast_one] using hb

/-- **Vanishing datum at `s`, interpolant**: if `f(s) = 0` then
`‖ℐ f (u)‖ ≤ 108 J³ M ‖u - s‖ / h` on `E_ρ([s, s + h])`. -/
theorem norm_fineInterpolantC_le_of_analytic_ge_of_left_eq_zero (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin J → V) {f : ℂ → V} {ρ M : ℝ} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f) (hf0 : f (s : ℂ) = 0)
    (hv : ∀ r, f ((lobattoNode J hJ s (s + h) r : ℝ) : ℂ) = v r) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖fineInterpolantC hJ s h v u‖ ≤ ((J : ℝ) ^ 3 * (108 * M) / h) * ‖u - (s : ℂ)‖ := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hd : lobattoNodalData (by omega : 0 < N) s (s + h) f = v := funext hv
  have := norm_lobattoInterpolateC_le_of_analytic_ge_of_left_eq_zero (by omega : 0 < N) s hh hρ hf
    hf0 hu
  rw [hd] at this
  have e : fineInterpolantC hJ s h v u = lobattoInterpolateC N s (s + h) v u := rfl
  rw [e]
  simpa only [Nat.cast_add, Nat.cast_one] using this

/-- **Vanishing datum at `s`, correction** (`‖u - s‖²`, two integrations): if `f(s) = 0` then
`‖𝒰 f (u)‖ ≤ 108 J³ M ‖u - s‖² / h` on `E_ρ([s, s + h])`, `ρ ≥ 1.04`. -/
theorem norm_fineNodalIntegralC_le_of_analytic_ge_of_left_eq_zero (hJ : 2 ≤ J) (s : ℝ)
    {h : ℝ} (hh : 0 < h) (v : Fin J → V) {f : ℂ → V} {ρ M : ℝ} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M f) (hf0 : f (s : ℂ) = 0)
    (hv : ∀ r, f ((lobattoNode J hJ s (s + h) r : ℝ) : ℂ) = v r) {u : ℂ}
    (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖fineNodalIntegralC hJ s h v u‖ ≤ ((J : ℝ) ^ 3 * (108 * M) / h) * ‖u - (s : ℂ)‖ ^ 2 := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hd : lobattoNodalData (by omega : 0 < N) s (s + h) f = v := funext hv
  have := norm_directFineNodalIntegralC_le_of_analytic_ge_of_left_eq_zero (by omega : 0 < N) s hh
    hρ hf hf0 hu
  rw [hd] at this
  have e : fineNodalIntegralC hJ s h v u = directFineNodalIntegralC s h v u := rfl
  rw [e]
  simpa only [Nat.cast_add, Nat.cast_one] using this

end AnalyticJ

end SqrtDiffusion.Predictor
