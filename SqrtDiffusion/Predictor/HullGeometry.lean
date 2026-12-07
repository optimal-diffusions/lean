import SqrtDiffusion.Predictor.DirectIntegral
import SqrtDiffusion.Predictor.EllipseGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar geometry of the posterior hull for direct integration

Scalar objects of `lem:integrated-picard-hull` (`eq:integrated-chebyshev-basis`,
`eq:integrated-natural-parameter-coefficients`) and the scalar claims of
`lem:natural-parameter-representation` of the v2 manuscript, on the actual dyadic panels of
`Predictor/Mesh.lean`. Nothing about posteriors is used here; the exponent identity that consumes
these weights is `Posterior/HullExponent.lean` (the weight `directHullWeight` has literally the
shape of `hullWeight` there with `κ = Fin J × Fin J`, `N = J²`, `A = h C_* ρ^r`).

Contents.
* `directPanelAntiderivative`, `integratedChebyshevBasisReal`, `integratedChebyshevBasis`: the
  antiderivatives `K_{j,r}`, built from the same `basedPolynomialPrimitive` that
  `integratedChebyshev` / `directCoarseNodalIntegral` use. `directCoarseNodalIntegral_eq_sum_basis`
  shows `Z^{[k+1]}_u - Z^E(u) = ∑_{j,r} K_{j,r}(u) c_{j,r}` for real `u` in the actual correction.
* `hullScale`, `hullLookAhead`, `hullTotalWeight`, `hullEulerOffset`, `directHullWeight`
  (`v_u`, `v₁ = e^{3h}`, `ς(u)`, `c_u`, `ς_{j,r,±}(u)`); `sum_directHullWeight` (`∑ ς_{j,r,±} = ς`).
* On the narrow ellipses `E_ρ(I_ι)`, `1 ≤ ρ ≤ 1.05`, with `3h ≤ log 2` and `C_* ≥ 32`:
  the ellipse avoids `s` (`|u - s| ≥ 0.999 |I_ι|`), `|ς| ≤ 2001/6000 < 1/2`,
  `|ς| ≳ |u - s|/h`, `|v K/(ς v₁ h ρ^r)| ≤ 8`, `|c_u| ≤ 17 |u - s| h`, every weight has
  `Re > 0` and `|Im| ≤ Re`, total real part `≤ 2001/6000` (`hull_coefficients_on_ellipse`).
* At real times: all weights are non-negative reals and `0 ≤ ς ≤ 1/3` (`hull_real_time`).
* The weights are restrictions of entire functions (`directHullWeightEntire`).
The panel index `ι` and `j` range over `Fin J` (`J` panels and `J` coefficients per panel, as in
the manuscript, where `J` is the number of nodes).
-/

noncomputable section

open Polynomial
open scoped BigOperators

namespace SqrtDiffusion.Predictor

/-! ### Integrated Chebyshev basis functions -/

section Basis

variable (J : ℕ) (s h : ℝ)

/-- The antiderivative polynomial `u ↦ ∫_{a_j}^u T_r(x_j(u')) du'` on the actual coarse panel `j`.
This is literally the polynomial `basedPolynomialPrimitive` that `integratedChebyshev`
(hence `directCoarseNodalIntegral`) integrates. -/
def directPanelAntiderivative (j : Fin J) (r : ℕ) : Polynomial ℝ :=
  basedPolynomialPrimitive (directCoarseEndpoint J s h j.castSucc)
    ((Chebyshev.T ℝ (r : ℤ)).comp
      (panelCoordinatePolynomial (directCoarseEndpoint J s h j.castSucc)
        (directCoarseEndpoint J s h j.succ)))

/-- The real integrated basis function `K_{j,r}` (`eq:integrated-chebyshev-basis`) while the
current panel is `ι`: the full integral for an earlier panel, the partial antiderivative for the
current panel, zero for a later one. -/
def integratedChebyshevBasisReal (ι j : Fin J) (r : ℕ) (u : ℝ) : ℝ :=
  if j < ι then (directPanelAntiderivative J s h j r).eval (directCoarseEndpoint J s h j.succ)
  else if j = ι then (directPanelAntiderivative J s h j r).eval u
  else 0

/-- The integrated basis function `K_{j,r}(u)` for complex `u`: constant on earlier panels, the
polynomial antiderivative of the current panel evaluated at `u`, and zero on later panels. -/
def integratedChebyshevBasis (ι j : Fin J) (r : ℕ) (u : ℂ) : ℂ :=
  if j < ι then
    (((directPanelAntiderivative J s h j r).eval (directCoarseEndpoint J s h j.succ) : ℝ) : ℂ)
  else if j = ι then ((directPanelAntiderivative J s h j r).map (algebraMap ℝ ℂ)).eval u
  else 0

variable {J s h}

theorem integratedChebyshevBasis_ofReal (ι j : Fin J) (r : ℕ) (u : ℝ) :
    integratedChebyshevBasis J s h ι j r (u : ℂ) = (integratedChebyshevBasisReal J s h ι j r u : ℂ) := by
  unfold integratedChebyshevBasis integratedChebyshevBasisReal
  split_ifs
  · rfl
  · rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]
  · simp

@[simp] theorem integratedChebyshevBasis_of_gt {ι j : Fin J} (hj : ι < j) (r : ℕ) (u : ℂ) :
    integratedChebyshevBasis J s h ι j r u = 0 := by
  simp [integratedChebyshevBasis, not_lt_of_gt hj, ne_of_gt hj]

/-- **Real-time expansion** `Z^{[k+1]}_u - Z^E(u) = ∑_{j,r} K_{j,r}(u) c_{j,r}` of the actual coarse
correction `directCoarseNodalIntegral`: on the panel `i`, it is the sum over all `j, r` of the
integrated basis functions times the stored Chebyshev coefficients of every panel. -/
theorem directCoarseNodalIntegral_eq_sum_basis {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin (N + 1) → Fin (N + 1) → E) (i : Fin (N + 1)) {u : ℝ}
    (hu : u ∈ directCoarsePanel (N + 1) s h i) :
    directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u =
      ∑ j : Fin (N + 1), ∑ r : Fin (N + 1),
        integratedChebyshevBasisReal (N + 1) s h i j r u • lobattoChebyshevCoefficient N (v j) r := by
  classical
  rw [directCoarseNodalIntegral_on_panel_dct hN s hh v i hu]
  have hprefix : directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v i =
      ∑ k : Fin (N + 1), if k < i then ∑ r : Fin (N + 1),
        (directPanelAntiderivative (N + 1) s h k r).eval (directCoarseEndpoint (N + 1) s h k.succ) •
          lobattoChebyshevCoefficient N (v k) r else 0 := by
    unfold directCoarseIntegralPrefix primitivePrefix
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [directCoarsePanelPrimitive_self, sub_zero]
      unfold directCoarsePanelPrimitive
      rw [integratedLobatto_eq_integratedChebyshev hN
        (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh k))]
      rfl
    · rfl
  have hterm : ∀ k : Fin (N + 1), ∑ r : Fin (N + 1),
      integratedChebyshevBasisReal (N + 1) s h i k r u • lobattoChebyshevCoefficient N (v k) r =
      (if k < i then ∑ r : Fin (N + 1),
        (directPanelAntiderivative (N + 1) s h k r).eval (directCoarseEndpoint (N + 1) s h k.succ) •
          lobattoChebyshevCoefficient N (v k) r else 0) +
      (if k = i then ∑ r : Fin (N + 1), (directPanelAntiderivative (N + 1) s h k r).eval u •
          lobattoChebyshevCoefficient N (v k) r else 0) := by
    intro k
    unfold integratedChebyshevBasisReal
    by_cases h1 : k < i
    · simp [h1, ne_of_lt h1]
    · by_cases h2 : k = i
      · subst h2; simp
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, ← hprefix]
  congr 1
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-! ### Size of the integrated basis functions -/

theorem eval_map_panelCoordinatePolynomial {a b : ℝ} (hab : a < b) (u : ℂ) :
    ((panelCoordinatePolynomial a b).map (algebraMap ℝ ℂ)).eval u = panelCoordinateC a b u := by
  have hd : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
  unfold panelCoordinatePolynomial panelCoordinateC
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Complex.coe_algebraMap]
  push_cast at hd ⊢
  field_simp
  ring

/-- The `r`-th Chebyshev antiderivative on a real panel at its right endpoint is bounded by the
panel length (the full integral of `|T_r| ≤ 1`). -/
theorem abs_panelAntiderivative_right_le {a b : ℝ} (hab : a < b) (r : ℕ) :
    |(basedPolynomialPrimitive a
      ((Chebyshev.T ℝ (r : ℤ)).comp (panelCoordinatePolynomial a b))).eval b| ≤ b - a := by
  set P := basedPolynomialPrimitive a
      ((Chebyshev.T ℝ (r : ℤ)).comp (panelCoordinatePolynomial a b)) with hP
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun x => P.eval x)
    (s := Set.Icc a b) (C := 1) (x := a) (y := b)
    (fun x _ => P.differentiableAt)
    (fun x hx => by
      rw [Polynomial.deriv, hP, derivative_basedPolynomialPrimitive]
      simp only [eval_comp, panelCoordinatePolynomial_eval, Real.norm_eq_abs]
      exact Chebyshev.abs_eval_T_real_le_one _ (abs_panelCoordinate_le_one hab hx))
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
  simpa [hP, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] using hmv

/-- On the Bernstein ellipse of the panel, the complexified antiderivative of the `r`-th Chebyshev
polynomial is bounded by `ρ^r |u - a|`: the straight segment from `a` to `u` lies in the convex
ellipse, where `|T_r| ≤ ρ^r`. -/
theorem norm_panelAntiderivative_complex_le {a b ρ : ℝ} (hab : a < b) (hρ : 1 ≤ ρ) (r : ℕ)
    {u : ℂ} (hu : u ∈ panelEllipse a b ρ) :
    ‖((basedPolynomialPrimitive a
      ((Chebyshev.T ℝ (r : ℤ)).comp (panelCoordinatePolynomial a b))).map
        (algebraMap ℝ ℂ)).eval u‖ ≤ ρ ^ r * ‖u - a‖ := by
  set P := basedPolynomialPrimitive a
      ((Chebyshev.T ℝ (r : ℤ)).comp (panelCoordinatePolynomial a b)) with hP
  have ha : (a : ℂ) ∈ panelEllipse a b ρ := ofReal_mem_panelEllipse hab hρ
    (Set.left_mem_Icc.mpr hab.le)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun x => (P.map (algebraMap ℝ ℂ)).eval x)
    (s := panelEllipse a b ρ) (C := ρ ^ r) (x := (a : ℂ)) (y := u)
    (fun x _ => (P.map (algebraMap ℝ ℂ)).differentiableAt)
    (fun x hx => by
      rw [Polynomial.deriv, Polynomial.derivative_map, hP, derivative_basedPolynomialPrimitive,
        Polynomial.map_comp, Polynomial.eval_comp, Chebyshev.map_T,
        eval_map_panelCoordinatePolynomial hab]
      exact norm_eval_T_panelCoordinateC_le hab hx r)
    (convex_panelEllipse hab hρ) ha hu
  have h0 : (P.map (algebraMap ℝ ℂ)).eval (a : ℂ) = 0 := by
    rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply, hP,
      basedPolynomialPrimitive_eval_self, map_zero]
  simpa [h0] using hmv

/-- Panel widths increase with the panel index. -/
theorem directCoarsePanel_width_mono (J : ℕ) (s : ℝ) {h : ℝ} (hh : 0 < h) {j ι : Fin J}
    (hjι : j ≤ ι) :
    directCoarseEndpoint J s h j.succ - directCoarseEndpoint J s h j.castSucc ≤
      directCoarseEndpoint J s h ι.succ - directCoarseEndpoint J s h ι.castSucc := by
  rw [directCoarsePanel_width, directCoarsePanel_width]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hjι)) (directCoarseStartup_pos J hh).le

/-- **Size of the integrated basis.** On the ellipse `E_ρ(I_ι)`, for every `j, r`,
`|K_{j,r}(u)| ≤ ρ^r max(|I_ι|, |u - inf I_ι|)`. For `j < ι` the real integral is at most `|I_j|`;
for `j = ι` the segment from the left endpoint to `u` lies in the convex ellipse; for `j > ι` the
function is zero. -/
theorem norm_integratedChebyshevBasis_le {J : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h) {ρ : ℝ}
    (hρ : 1 ≤ ρ) (ι j : Fin J) (r : ℕ) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ) :
    ‖integratedChebyshevBasis J s h ι j r u‖ ≤
      ρ ^ r * max (directCoarseEndpoint J s h ι.succ - directCoarseEndpoint J s h ι.castSucc)
        ‖u - (directCoarseEndpoint J s h ι.castSucc : ℂ)‖ := by
  have hρr : 1 ≤ ρ ^ r := one_le_pow₀ hρ
  have hw : 0 ≤ directCoarseEndpoint J s h ι.succ - directCoarseEndpoint J s h ι.castSucc :=
    (directCoarsePanel_width_pos J s hh ι).le
  unfold integratedChebyshevBasis
  split_ifs with h1 h2
  · rw [Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ directCoarseEndpoint J s h j.succ - directCoarseEndpoint J s h j.castSucc :=
          abs_panelAntiderivative_right_le (sub_pos.mp (directCoarsePanel_width_pos J s hh j)) r
      _ ≤ directCoarseEndpoint J s h ι.succ - directCoarseEndpoint J s h ι.castSucc :=
          directCoarsePanel_width_mono J s hh h1.le
      _ ≤ _ := by
          calc _ ≤ 1 * max _ _ := by rw [one_mul]; exact le_max_left _ _
            _ ≤ _ := mul_le_mul_of_nonneg_right hρr (le_trans hw (le_max_left _ _))
  · subst h2
    calc _ ≤ ρ ^ r * ‖u - (directCoarseEndpoint J s h j.castSucc : ℂ)‖ :=
          norm_panelAntiderivative_complex_le (sub_pos.mp (directCoarsePanel_width_pos J s hh j)) hρ r hu
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (le_trans hw (le_max_left _ _))

end Basis

/-! ### Geometry of a narrow Bernstein ellipse -/

/-- For `1 ≤ ρ ≤ 21/20` the focal sum bound `ρ + ρ⁻¹ ≤ 841/420`. -/
theorem add_inv_le_of_le_21_20 {ρ : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) :
    ρ + ρ⁻¹ ≤ 841 / 420 := by
  have hρ0 : 0 < ρ := by linarith
  rw [← sub_nonneg]
  have : 841 / 420 - (ρ + ρ⁻¹) = (21 / 20 - ρ) * (ρ - 20 / 21) / ρ := by
    field_simp; ring
  rw [this]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hρ0.le

/-- **Ellipses with `ρ ≤ 1.05` are nearly the real panel.** For `u` in the filled ellipse of
`[a, a + w]`: `Re u ≥ a - w/1000`, `|Im u| ≤ w/20`, `|u - a| ≤ 1.001 w`. -/
theorem panelEllipse_geometry {a w ρ : ℝ} (hw : 0 < w) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) {u : ℂ}
    (hu : u ∈ panelEllipse a (a + w) ρ) :
    a - w / 1000 ≤ u.re ∧ |u.im| ≤ w / 20 ∧ ‖u - (a : ℂ)‖ ≤ 1001 / 1000 * w := by
  have hab : a < a + w := by linarith
  rw [mem_panelEllipse_iff_foci hab hρ] at hu
  have hsq := add_inv_le_of_le_21_20 hρ hρ'
  have hfoc : ‖u - (a : ℂ)‖ + ‖u - ((a + w : ℝ) : ℂ)‖ ≤ w * (841 / 840) := by
    have : (a + w - a) * (ρ + ρ⁻¹) / 2 ≤ w * (841 / 840) := by nlinarith
    exact hu.trans (by simpa using this)
  set x := u.re - a with hx
  set y := u.im with hy
  set d1 := ‖u - (a : ℂ)‖ with hd1
  set d2 := ‖u - ((a + w : ℝ) : ℂ)‖ with hd2
  have hd1x : -x ≤ d1 := by
    have := Complex.abs_re_le_norm (u - (a : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    have h2 := neg_abs_le (u.re - a)
    linarith
  have hd2x : w - x ≤ d2 := by
    have := Complex.abs_re_le_norm (u - ((a + w : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    have h2 := neg_abs_le (u.re - (a + w))
    linarith
  have hd1nn : 0 ≤ d1 := norm_nonneg _
  have htri : d1 ≤ d2 + w := by
    have := norm_sub_le_norm_sub_add_norm_sub u (((a + w : ℝ)) : ℂ) (a : ℂ)
    have e : ‖((a + w : ℝ) : ℂ) - (a : ℂ)‖ = w := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      ring
    linarith
  have hd1sq : d1 ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hd1, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  have hG3 : d1 ≤ 1001 / 1000 * w := by linarith
  have hG1 : a - w / 1000 ≤ u.re := by linarith
  refine ⟨hG1, ?_, hG3⟩
  have hd1x2 : d1 ≤ x + w / 840 := by linarith
  have hxd1 : x ≤ d1 := by
    have := le_abs_self x
    have h3 : |x| ≤ d1 := by
      have := Complex.abs_re_le_norm (u - (a : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      exact this
    linarith
  have hy2 : y ^ 2 ≤ (w / 20) ^ 2 := by
    have h1 : d1 ^ 2 ≤ (x + w / 840) ^ 2 := by
      apply pow_le_pow_left₀ hd1nn hd1x2
    nlinarith [sq_nonneg w]
  exact abs_le_of_sq_le_sq hy2 (by linarith)

/-! ### The total weight `ς(u) = (v_u² - 1)/(v₁² - 1)` -/

/-- Convexity of the exponential: `e^y - 1 ≤ (y/y₀)(e^{y₀} - 1)` for `0 ≤ y ≤ y₀`. -/
theorem exp_sub_one_le_div_mul {y y₀ : ℝ} (hy : 0 ≤ y) (hy₀ : 0 < y₀) (hyy : y ≤ y₀) :
    Real.exp y - 1 ≤ y / y₀ * (Real.exp y₀ - 1) := by
  have hb : 0 ≤ y / y₀ := div_nonneg hy hy₀.le
  have hb1 : y / y₀ ≤ 1 := (div_le_one hy₀).mpr hyy
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ y₀) (by linarith : 0 ≤ 1 - y / y₀) hb
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
  have e : y / y₀ * y₀ = y := div_mul_cancel₀ y hy₀.ne'
  rw [e] at this
  nlinarith

theorem exp_six_mul_sub_one_le {h : ℝ} (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) :
    Real.exp (6 * h) - 1 ≤ 13 * h := by
  have hl := Real.log_two_gt_d9
  have h4 : Real.exp (2 * Real.log 2) = 4 := by
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
  have := exp_sub_one_le_div_mul (y := 6 * h) (y₀ := 2 * Real.log 2) (by linarith)
    (by linarith) (by linarith)
  rw [h4] at this
  have h5 : 6 * h / (2 * Real.log 2) * (4 - 1) ≤ 13 * h := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem exp_six_mul_sub_one_pos {h : ℝ} (hh : 0 < h) : 0 < Real.exp (6 * h) - 1 := by
  have := Real.add_one_lt_exp (x := 6 * h) (by linarith)
  linarith

theorem exp_three_sq_sub_one {h : ℝ} :
    Complex.exp ((3 * h : ℝ) : ℂ) ^ 2 - 1 = ((Real.exp (6 * h) - 1 : ℝ) : ℂ) := by
  rw [← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * ((3 * h : ℝ) : ℂ) = ((6 * h : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]

/-- **Bounds for `ς`.** Let `ζ = u - s` with `Re ζ > 0`, `|Im ζ| ≤ Re ζ / 19`, `|ζ| ≤ 1.0005 h`, and
`3h ≤ log 2`. Then `ς = (e^{2ζ} - 1)/(e^{6h} - 1)` has `|ς| ≤ 2001/6000 < 1/2`,
`Re ς ≥ Re ζ/(7h)`, and `|Im ς| ≤ Re ς / 9` (a sector of half-angle below `6.4°`). -/
theorem totalWeight_bounds {ζ ς : ℂ} {h : ℝ} (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hX : 0 < ζ.re) (hY : |ζ.im| ≤ ζ.re / 19) (hζ : ‖ζ‖ ≤ 2001 / 2000 * h)
    (hς : ς = (Complex.exp ζ ^ 2 - 1) / (Complex.exp ((3 * h : ℝ) : ℂ) ^ 2 - 1)) :
    ‖ς‖ ≤ 2001 / 6000 ∧ ζ.re / (7 * h) ≤ ς.re ∧ |ς.im| ≤ ς.re / 9 := by
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  set D : ℝ := Real.exp (6 * h) - 1 with hD
  have hDpos : 0 < D := exp_six_mul_sub_one_pos hh
  have hD13 : D ≤ 13 * h := exp_six_mul_sub_one_le hh h3
  rw [exp_three_sq_sub_one] at hς
  have hE : Complex.exp ζ ^ 2 - 1 = Complex.exp (2 * ζ) - 1 := by
    rw [show (2 : ℂ) * ζ = ((2 : ℕ) : ℂ) * ζ by norm_num, Complex.exp_nat_mul]
  -- (1) modulus
  have h1 : ‖ς‖ ≤ 2001 / 6000 := by
    rw [hς, hE, norm_div, Complex.norm_real, Real.norm_of_nonneg hDpos.le,
      div_le_iff₀ hDpos]
    have h2 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (2 * ζ) 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] at h2
    have h3' : ‖2 * ζ‖ = 2 * ‖ζ‖ := by simp
    rw [h3'] at h2
    have h4 := exp_sub_one_le_div_mul (y := 2 * ‖ζ‖) (y₀ := 6 * h) (by positivity) (by positivity)
      (by linarith)
    have h5 : 2 * ‖ζ‖ / (6 * h) * D ≤ 2001 / 6000 * D := by
      apply mul_le_mul_of_nonneg_right _ hDpos.le
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- real and imaginary parts of `e^{2ζ} - 1`
  set X := ζ.re with hXdef
  set Y := ζ.im with hYdef
  have hXle : X ≤ ‖ζ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm ζ)
  have hX2 : 2 * X ≤ Real.log 2 := by nlinarith
  have hexp2 : Real.exp (2 * X) ≤ 2 := by
    calc Real.exp (2 * X) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hX2
      _ = 2 := Real.exp_log (by norm_num)
  have hexp1 : 1 + 2 * X ≤ Real.exp (2 * X) := by linarith [Real.add_one_le_exp (2 * X)]
  have hY2 : Y ^ 2 ≤ (X / 19) ^ 2 := sq_le_sq' (by linarith [abs_le.mp hY]) (abs_le.mp hY).2
  have hXsmall : X ≤ 2001 / 2000 * h := hXle.trans hζ
  have hre : (Complex.exp (2 * ζ) - 1).re = Real.exp (2 * X) * Real.cos (2 * Y) - 1 := by
    simp [Complex.exp_re, hXdef, hYdef]
  have him : (Complex.exp (2 * ζ) - 1).im = Real.exp (2 * X) * Real.sin (2 * Y) := by
    simp [Complex.exp_im, hXdef, hYdef]
  have hcos : 1 - 2 * Y ^ 2 ≤ Real.cos (2 * Y) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Y)
    nlinarith
  have hsin : |Real.sin (2 * Y)| ≤ 2 * |Y| := by
    have := Real.abs_sin_le_abs (x := 2 * Y)
    rw [abs_mul] at this
    simpa using this
  -- lower bound for the real part
  have hreLB : 199 / 100 * X ≤ (Complex.exp (2 * ζ) - 1).re := by
    rw [hre]
    have hexpos : 0 < Real.exp (2 * X) := Real.exp_pos _
    have h6 : Real.exp (2 * X) * (1 - 2 * Y ^ 2) ≤ Real.exp (2 * X) * Real.cos (2 * Y) :=
      mul_le_mul_of_nonneg_left hcos hexpos.le
    have h7 : Real.exp (2 * X) * (2 * Y ^ 2) ≤ 2 * (2 * Y ^ 2) :=
      mul_le_mul_of_nonneg_right hexp2 (by positivity)
    have h8 : Y ^ 2 ≤ X ^ 2 / 361 := by nlinarith
    have h9 : X ^ 2 ≤ X * (0.2312) := by nlinarith
    nlinarith
  have himUB : |(Complex.exp (2 * ζ) - 1).im| ≤ 4 * |Y| := by
    rw [him, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (2 * X) * |Real.sin (2 * Y)| ≤ 2 * (2 * |Y|) :=
          mul_le_mul hexp2 hsin (abs_nonneg _) (by norm_num)
      _ = 4 * |Y| := by ring
  have hreς : ς.re = (Complex.exp (2 * ζ) - 1).re / D := by
    rw [hς, hE, Complex.div_ofReal_re]
  have himς : ς.im = (Complex.exp (2 * ζ) - 1).im / D := by
    rw [hς, hE, Complex.div_ofReal_im]
  refine ⟨h1, ?_, ?_⟩
  · rw [hreς, le_div_iff₀ hDpos]
    have : X / (7 * h) * D ≤ X / (7 * h) * (13 * h) :=
      mul_le_mul_of_nonneg_left hD13 (by positivity)
    have e : X / (7 * h) * (13 * h) = 13 / 7 * X := by field_simp
    nlinarith
  · rw [himς, hreς, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
    have : (Complex.exp (2 * ζ) - 1).re / D / 9 * D = (Complex.exp (2 * ζ) - 1).re / 9 := by
      field_simp
    rw [this]
    nlinarith [abs_nonneg Y]

/-! ### The manuscript's scalar objects -/

/-- The scale factor `v_u = e^{u - s}`. -/
def hullScale (s : ℝ) (u : ℂ) : ℂ := Complex.exp (u - (s : ℂ))

/-- The scale factor `v₁ = e^{u₊ - s} = e^{3h}` of the Euler look-ahead point. -/
def hullLookAhead (h : ℝ) : ℂ := Complex.exp ((3 * h : ℝ) : ℂ)

/-- The total weight `ς(u) = (v_u² - 1)/(v₁² - 1)` of `lem:natural-parameter-representation`. -/
def hullTotalWeight (s h : ℝ) (u : ℂ) : ℂ :=
  (hullScale s u ^ 2 - 1) / (hullLookAhead h ^ 2 - 1)

/-- The Euler-offset coefficient `c_u = (v_u - 1)(v₁ - v_u)/(v₁ + 1)`. -/
def hullEulerOffset (s h : ℝ) (u : ℂ) : ℂ :=
  (hullScale s u - 1) * (hullLookAhead h - hullScale s u) / (hullLookAhead h + 1)

/-- The sign `±1` attached to `Bool`: `true ↦ +1`, `false ↦ -1`. -/
def hullSign (b : Bool) : ℂ := if b then 1 else -1

/-- The weight `ς_{j,r,±}(u) = ς(u)/(2J²) (1 ± v_u K_{j,r}(u)/(ς(u) v₁ h C_* ρ^r))` of
`eq:integrated-natural-parameter-coefficients`, on the current panel `ι`. -/
def directHullWeight (J : ℕ) (s h Cstar ρ : ℝ) (ι j r : Fin J) (b : Bool) (u : ℂ) : ℂ :=
  hullTotalWeight s h u / (2 * ((J * J : ℕ) : ℂ)) *
    (1 + hullSign b * (hullScale s u * integratedChebyshevBasis J s h ι j r u /
      (hullTotalWeight s h u * hullLookAhead h * ((h * Cstar * ρ ^ (r : ℕ) : ℝ) : ℂ))))

theorem hullLookAhead_sq_sub_one {h : ℝ} :
    hullLookAhead h ^ 2 - 1 = ((Real.exp (6 * h) - 1 : ℝ) : ℂ) := exp_three_sq_sub_one

theorem hullLookAhead_sq_sub_one_ne_zero {h : ℝ} (hh : 0 < h) : hullLookAhead h ^ 2 - 1 ≠ 0 := by
  rw [hullLookAhead_sq_sub_one]
  exact_mod_cast (exp_six_mul_sub_one_pos hh).ne'

/-- `ς (v₁² - 1) = v² - 1` (the quadratic relation used in the exponent identity). -/
theorem hullTotalWeight_mul_sub_one {s h : ℝ} (hh : 0 < h) (u : ℂ) :
    hullTotalWeight s h u * (hullLookAhead h ^ 2 - 1) = hullScale s u ^ 2 - 1 := by
  unfold hullTotalWeight
  field_simp [hullLookAhead_sq_sub_one_ne_zero hh]

/-- `ς (v₁ - 1) + c = v - 1` (the linear relation). -/
theorem hullTotalWeight_add_offset {s h : ℝ} (hh : 0 < h) (u : ℂ) :
    hullTotalWeight s h u * (hullLookAhead h - 1) + hullEulerOffset s h u =
      hullScale s u - 1 := by
  have hne := hullLookAhead_sq_sub_one_ne_zero hh
  have h1 : hullLookAhead h + 1 ≠ 0 := fun h0 => hne (by
    have : hullLookAhead h ^ 2 - 1 = (hullLookAhead h + 1) * (hullLookAhead h - 1) := by ring
    rw [this, h0, zero_mul])
  have h2 : hullLookAhead h - 1 ≠ 0 := fun h0 => hne (by
    have : hullLookAhead h ^ 2 - 1 = (hullLookAhead h + 1) * (hullLookAhead h - 1) := by ring
    rw [this, h0, mul_zero])
  unfold hullTotalWeight hullEulerOffset
  field_simp
  ring

/-- **The weights sum to `ς(u)`.** -/
theorem sum_directHullWeight {J : ℕ} (hJ : J ≠ 0) (s h Cstar ρ : ℝ) (ι : Fin J) (u : ℂ) :
    ∑ j : Fin J, ∑ r : Fin J, ∑ b : Bool, directHullWeight J s h Cstar ρ ι j r b u =
      hullTotalWeight s h u := by
  have hN : ((J * J : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero hJ hJ
  have hpair : ∀ j r : Fin J, ∑ b : Bool, directHullWeight J s h Cstar ρ ι j r b u =
      hullTotalWeight s h u / ((J * J : ℕ) : ℂ) := by
    intro j r
    rw [Fintype.sum_bool]
    simp only [directHullWeight, hullSign, ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-! ### Panel geometry -/

/-- The dyadic panel `ι` is `[s + w, s + 2w]` with `w = 2^ι τ₀ > 0` and `2w ≤ h`. -/
theorem directCoarsePanel_geometry (J : ℕ) (s : ℝ) {h : ℝ} (hh : 0 < h) (ι : Fin J) :
    ∃ w : ℝ, 0 < w ∧ 2 * w ≤ h ∧ directCoarseEndpoint J s h ι.castSucc = s + w ∧
      directCoarseEndpoint J s h ι.succ = (s + w) + w := by
  refine ⟨2 ^ (ι : ℕ) * directCoarseStartup J h, ?_, ?_, ?_, ?_⟩
  · exact mul_pos (pow_pos (by norm_num) _) (directCoarseStartup_pos J hh)
  · have h1 : (2 : ℝ) ^ ((ι : ℕ) + 1) ≤ 2 ^ J :=
      pow_le_pow_right₀ (by norm_num) (by exact ι.2)
    have h2 : (2 : ℝ) ^ J * directCoarseStartup J h = h := by
      unfold directCoarseStartup
      field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 (directCoarseStartup_pos J hh).le
    rw [pow_succ, h2] at h3
    linarith
  · simp [directCoarseEndpoint]
  · simp only [directCoarseEndpoint, Fin.val_succ, pow_succ]
    ring

/-- **Displacements on a narrow ellipse.** For `u ∈ E_ρ(I_ι)` with `1 ≤ ρ ≤ 1.05`, with `w = |I_ι|`:
`Re(u - s) ≥ 0.999 w` (so the ellipse avoids the starting time `s`), `|Im(u - s)| ≤ Re(u - s)/19`,
`|u - s| ≤ 1.0005 h` and `|u - inf I_ι| ≤ 1.001 w`. -/
theorem panel_displacement {J : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hρ' : ρ ≤ 21 / 20) (ι : Fin J) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ) :
    ∃ w : ℝ, 0 < w ∧ 2 * w ≤ h ∧ directCoarseEndpoint J s h ι.castSucc = s + w ∧
      directCoarseEndpoint J s h ι.succ = (s + w) + w ∧
      999 / 1000 * w ≤ (u - (s : ℂ)).re ∧ |(u - (s : ℂ)).im| ≤ (u - (s : ℂ)).re / 19 ∧
      ‖u - (s : ℂ)‖ ≤ 2001 / 2000 * h ∧ ‖u - (directCoarseEndpoint J s h ι.castSucc : ℂ)‖ ≤
        1001 / 1000 * w := by
  obtain ⟨w, hw, hwh, hl, hr⟩ := directCoarsePanel_geometry J s hh ι
  rw [hl, hr] at hu
  obtain ⟨g1, g2, g3⟩ := panelEllipse_geometry hw hρ hρ' hu
  refine ⟨w, hw, hwh, hl, hr, ?_, ?_, ?_, by rw [hl]; exact g3⟩
  · simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  · simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have : 999 / 1000 * w ≤ u.re - s := by linarith
    calc |u.im| ≤ w / 20 := g2
      _ ≤ (u.re - s) / 19 := by linarith
  · have h1 : ‖u - (s : ℂ)‖ ≤ ‖u - ((s + w : ℝ) : ℂ)‖ + ‖((s + w : ℝ) : ℂ) - (s : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub u _ _
    have e : ‖((s + w : ℝ) : ℂ) - (s : ℂ)‖ = w := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      ring
    have g3' : ‖u - ((s + w : ℝ) : ℂ)‖ ≤ 1001 / 1000 * w := g3
    linarith

theorem hullLookAhead_eq (h : ℝ) : hullLookAhead h = ((Real.exp (3 * h) : ℝ) : ℂ) := by
  unfold hullLookAhead
  rw [Complex.ofReal_exp]

theorem norm_hullLookAhead (h : ℝ) : ‖hullLookAhead h‖ = Real.exp (3 * h) := by
  rw [hullLookAhead_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_hullScale_le {s h : ℝ} (hh : 0 < h) {u : ℂ}
    (hu : ‖u - (s : ℂ)‖ ≤ 2001 / 2000 * h) : ‖hullScale s u‖ ≤ Real.exp (3 * h) := by
  unfold hullScale
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have := Complex.abs_re_le_norm (u - (s : ℂ))
  have h2 := le_abs_self (u - (s : ℂ)).re
  linarith

/-- **`|c_u| ≲ |u - s| h`**, with the explicit constant `17`. -/
theorem norm_hullEulerOffset_le {s h : ℝ} (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) {u : ℂ}
    (hu : ‖u - (s : ℂ)‖ ≤ 2001 / 2000 * h) :
    ‖hullEulerOffset s h u‖ ≤ 17 * ‖u - (s : ℂ)‖ * h := by
  have hl' := Real.log_two_lt_d9
  set ζ := u - (s : ℂ) with hζ
  have hh1 : h ≤ 0.2311 := by linarith
  have hv : ‖hullScale s u - 1‖ ≤ 2 * ‖ζ‖ := by
    unfold hullScale
    exact Complex.norm_exp_sub_one_le (by nlinarith)
  have hvn : ‖hullScale s u‖ ≤ 2 := by
    refine (norm_hullScale_le hh hu).trans ?_
    calc Real.exp (3 * h) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h3
      _ = 2 := Real.exp_log (by norm_num)
  have hdiff : hullLookAhead h - hullScale s u =
      hullScale s u * (Complex.exp (((3 * h : ℝ) : ℂ) - ζ) - 1) := by
    unfold hullLookAhead hullScale
    rw [mul_sub, ← Complex.exp_add, mul_one]
    simp [hζ]
  have h3z : ‖((3 * h : ℝ) : ℂ) - ζ‖ ≤ 41 / 10 * h := by
    have := norm_sub_le (((3 * h : ℝ) : ℂ)) ζ
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith
  have hexp : ‖Complex.exp (((3 * h : ℝ) : ℂ) - ζ) - 1‖ ≤ 2 * (41 / 10 * h) :=
    (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have hv1 : ‖hullLookAhead h - hullScale s u‖ ≤ 2 * (2 * (41 / 10 * h)) := by
    rw [hdiff, norm_mul]
    exact mul_le_mul hvn hexp (norm_nonneg _) (by norm_num)
  have hp : 2 ≤ ‖hullLookAhead h + 1‖ := by
    rw [hullLookAhead_eq]
    have : ((Real.exp (3 * h) : ℝ) : ℂ) + 1 = ((Real.exp (3 * h) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := Real.add_one_le_exp (3 * h)
    linarith
  unfold hullEulerOffset
  rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
  have := mul_le_mul hv hv1 (norm_nonneg _) (by positivity)
  have h17 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 17 * ‖ζ‖ * h)
  nlinarith [norm_nonneg ζ]

/-- **`ς` on a narrow ellipse.** For `u ∈ E_ρ(I_ι)`, `1 ≤ ρ ≤ 1.05`, `3h ≤ log 2`, with `w = |I_ι|`:
the ellipse avoids the starting time (`|u - s| ≥ 0.999 w`), and
`|ς(u)| ≤ 2001/6000 < 1/2`, `Re ς(u) ≥ 0.999 w/(7h)` (so `|ς(u)| ≳ |u - s|/h`),
`|Im ς(u)| ≤ Re ς(u)/9`. -/
theorem hullTotalWeight_on_ellipse {J : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {ρ : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (ι : Fin J) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ) :
    ∃ w : ℝ, 0 < w ∧ 2 * w ≤ h ∧ directCoarseEndpoint J s h ι.castSucc = s + w ∧
      directCoarseEndpoint J s h ι.succ = (s + w) + w ∧
      999 / 1000 * w ≤ ‖u - (s : ℂ)‖ ∧ ‖u - (s : ℂ)‖ ≤ 2001 / 2000 * h ∧
      ‖u - (directCoarseEndpoint J s h ι.castSucc : ℂ)‖ ≤ 1001 / 1000 * w ∧
      ‖hullTotalWeight s h u‖ ≤ 2001 / 6000 ∧
      999 / 7000 * (w / h) ≤ (hullTotalWeight s h u).re ∧
      |(hullTotalWeight s h u).im| ≤ (hullTotalWeight s h u).re / 9 := by
  obtain ⟨w, hw, hwh, hl, hr, hre, him, hnorm, hnorm2⟩ := panel_displacement s hh hρ hρ' ι hu
  have hX : 0 < (u - (s : ℂ)).re := by linarith
  obtain ⟨b1, b2, b3⟩ := totalWeight_bounds (ζ := u - (s : ℂ)) (ς := hullTotalWeight s h u)
    hh h3 hX him hnorm rfl
  refine ⟨w, hw, hwh, hl, hr, ?_, hnorm, hnorm2, b1, ?_, b3⟩
  · exact (hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  · refine le_trans ?_ b2
    calc 999 / 7000 * (w / h) = (999 / 1000 * w) / (7 * h) := by field_simp; ring
      _ ≤ (u - (s : ℂ)).re / (7 * h) := div_le_div_of_nonneg_right hre (by positivity)

theorem ne_start_of_mem_panelEllipse {J : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {ρ : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (ι : Fin J) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ) : u ≠ (s : ℂ) := by
  obtain ⟨w, hw, -, -, -, h1, -⟩ := hullTotalWeight_on_ellipse s hh h3 hρ hρ' ι hu
  intro heq
  rw [heq, sub_self, norm_zero] at h1
  linarith

theorem hullTotalWeight_ne_zero_of_mem_panelEllipse {J : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {ρ : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (ι : Fin J) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ) : hullTotalWeight s h u ≠ 0 := by
  obtain ⟨w, hw, -, -, -, -, -, -, -, h1, -⟩ := hullTotalWeight_on_ellipse s hh h3 hρ hρ' ι hu
  intro h0
  rw [h0, Complex.zero_re] at h1
  have : 0 < 999 / 7000 * (w / h) := by positivity
  linarith

/-- **The scaled ratio is bounded:** `|v_u K_{j,r}(u)/(ς(u) v₁ h ρ^r)| ≤ 8` on the ellipse
(the manuscript's `≲ 1`), i.e. with `C_*` in the denominator the bound is `8/C_*`. -/
theorem norm_hull_ratio_le {J : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    {ρ Cstar : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 0 < Cstar) (ι j r : Fin J) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ) :
    ‖hullScale s u * integratedChebyshevBasis J s h ι j r u /
      (hullTotalWeight s h u * hullLookAhead h * ((h * Cstar * ρ ^ (r : ℕ) : ℝ) : ℂ))‖ ≤
      8 / Cstar := by
  obtain ⟨w, hw, hwh, hl, hr, hsw, hus, hua, hςn, hςre, hςim⟩ :=
    hullTotalWeight_on_ellipse s hh h3 hρ hρ' ι hu
  have hK := norm_integratedChebyshevBasis_le s hh hρ ι j r hu
  have hwidth : directCoarseEndpoint J s h ι.succ - directCoarseEndpoint J s h ι.castSucc = w := by
    rw [hl, hr]; ring
  rw [hwidth] at hK
  have hK2 : ‖integratedChebyshevBasis J s h ι j r u‖ ≤ ρ ^ (r : ℕ) * (1001 / 1000 * w) := by
    refine hK.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) hua) (by positivity))
  have hv : ‖hullScale s u‖ ≤ ‖hullLookAhead h‖ := by
    rw [norm_hullLookAhead]; exact norm_hullScale_le hh hus
  have hv₁pos : 0 < ‖hullLookAhead h‖ := by rw [norm_hullLookAhead]; exact Real.exp_pos _
  have hςpos : 999 / 7000 * (w / h) ≤ ‖hullTotalWeight s h u‖ :=
    hςre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hρ0 : 0 < ρ := by linarith
  have hρr : 0 < ρ ^ (r : ℕ) := by positivity
  have hςn0 : 0 < ‖hullTotalWeight s h u‖ := lt_of_lt_of_le (by positivity) hςpos
  have hA : 0 < h * Cstar * ρ ^ (r : ℕ) := by positivity
  have hden : 0 < ‖hullTotalWeight s h u * hullLookAhead h *
      ((h * Cstar * ρ ^ (r : ℕ) : ℝ) : ℂ)‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le]
    positivity
  rw [norm_div, div_le_iff₀ hden]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le]
  have e1 : 8 / Cstar * (‖hullTotalWeight s h u‖ * ‖hullLookAhead h‖ * (h * Cstar * ρ ^ (r : ℕ))) =
      8 * ‖hullTotalWeight s h u‖ * ‖hullLookAhead h‖ * (h * ρ ^ (r : ℕ)) := by
    field_simp
  rw [e1]
  have h2 : 8 * (999 / 7000 * (w / h)) * ‖hullLookAhead h‖ * (h * ρ ^ (r : ℕ)) ≤
      8 * ‖hullTotalWeight s h u‖ * ‖hullLookAhead h‖ * (h * ρ ^ (r : ℕ)) := by
    gcongr
  have h3' : 8 * (999 / 7000 * (w / h)) * ‖hullLookAhead h‖ * (h * ρ ^ (r : ℕ)) =
      7992 / 7000 * w * ‖hullLookAhead h‖ * ρ ^ (r : ℕ) := by
    field_simp
    norm_num
  have h4 : ‖hullScale s u‖ * ‖integratedChebyshevBasis J s h ι j r u‖ ≤
      ‖hullLookAhead h‖ * (ρ ^ (r : ℕ) * (1001 / 1000 * w)) :=
    mul_le_mul hv hK2 (norm_nonneg _) hv₁pos.le
  nlinarith [mul_pos hw hv₁pos, mul_pos (mul_pos hw hv₁pos) hρr]

/-- Sector algebra: `a₁/c · (1 + z)` with `a₁` in the `1/9`-sector and `|z| ≤ 1/4` is in the sector
`|Im| ≤ Re`, with positive real part. -/
theorem sector_mul_aux {a₁ z : ℂ} {c : ℝ} (hc : 0 < c) (h1 : 0 < a₁.re)
    (h2 : |a₁.im| ≤ a₁.re / 9) (hz : ‖z‖ ≤ 1 / 4) :
    0 < (a₁ / (c : ℂ) * (1 + z)).re ∧ |(a₁ / (c : ℂ) * (1 + z)).im| ≤ (a₁ / (c : ℂ) * (1 + z)).re := by
  have hzre : |z.re| ≤ 1 / 4 := (Complex.abs_re_le_norm z).trans hz
  have hzim : |z.im| ≤ 1 / 4 := (Complex.abs_im_le_norm z).trans hz
  have hz1 := abs_le.mp hzre
  have hz2 := abs_le.mp hzim
  have h3 := abs_le.mp h2
  rw [mul_comm, ← mul_div_assoc, Complex.div_ofReal_re, Complex.div_ofReal_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, zero_add]
  have hre : 0 < (1 + z.re) * a₁.re - z.im * a₁.im := by nlinarith
  refine ⟨div_pos hre hc, ?_⟩
  rw [abs_div, abs_of_pos hc]
  apply div_le_div_of_nonneg_right _ hc.le
  rw [abs_le]
  constructor <;> nlinarith

theorem norm_hullSign (b : Bool) : ‖hullSign b‖ = 1 := by
  cases b <;> simp [hullSign]

/-- **Sector condition for every weight on the narrow ellipse** (`eq:interpolation-coefficients`):
for `C_* ≥ 32`, `1 ≤ ρ ≤ 1.05`, `3h ≤ log 2`, every weight `ς_{j,r,±}(u)` with `u ∈ E_ρ(I_ι)` has
`Re > 0` and `|Im| ≤ Re` (so the constant in `|Im ς_i| ≲ Re ς_i` is `1`). -/
theorem directHullWeight_sector {J : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    {ρ Cstar : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 32 ≤ Cstar) (ι j r : Fin J) (b : Bool)
    {u : ℂ} (hu : u ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ) :
    0 < (directHullWeight J s h Cstar ρ ι j r b u).re ∧
      |(directHullWeight J s h Cstar ρ ι j r b u).im| ≤
        (directHullWeight J s h Cstar ρ ι j r b u).re := by
  obtain ⟨w, hw, hwh, hl, hr, hsw, hus, hua, hςn, hςre, hςim⟩ :=
    hullTotalWeight_on_ellipse s hh h3 hρ hρ' ι hu
  have hJ : 0 < J := Fin.pos j
  have hCpos : 0 < Cstar := by linarith
  have hR := norm_hull_ratio_le s hh h3 hρ hρ' hCpos ι j r hu
  have hR' : ‖hullSign b * (hullScale s u * integratedChebyshevBasis J s h ι j r u /
      (hullTotalWeight s h u * hullLookAhead h * ((h * Cstar * ρ ^ (r : ℕ) : ℝ) : ℂ)))‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_hullSign, one_mul]
    refine hR.trans ?_
    rw [div_le_iff₀ hCpos]
    linarith
  have hςre0 : 0 < (hullTotalWeight s h u).re := lt_of_lt_of_le (by positivity) hςre
  have hc : (2 : ℂ) * ((J * J : ℕ) : ℂ) = ((2 * ((J * J : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hcpos : 0 < 2 * ((J * J : ℕ) : ℝ) := by positivity
  unfold directHullWeight
  rw [hc]
  exact sector_mul_aux hcpos hςre0 hςim hR'

/-- **Cap on the total real part.** The real parts of all `2J²` weights sum to `Re ς(u)`, which is
at most `2001/6000 < 1/2`; this is the cap `ς̄ ≤ ς₀ < 1/2`. -/
theorem sum_re_directHullWeight_le {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {ρ : ℝ} (Cstar : ℝ) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (ι : Fin J)
    {u : ℂ} (hu : u ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ) :
    ∑ j : Fin J, ∑ r : Fin J, ∑ b : Bool, (directHullWeight J s h Cstar ρ ι j r b u).re =
        (hullTotalWeight s h u).re ∧
      (hullTotalWeight s h u).re ≤ 2001 / 6000 ∧ (2001 / 6000 : ℝ) < 1 / 2 := by
  obtain ⟨w, hw, hwh, hl, hr, hsw, hus, hua, hςn, hςre, hςim⟩ :=
    hullTotalWeight_on_ellipse s hh h3 hρ hρ' ι hu
  refine ⟨?_, ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hςn, by norm_num⟩
  simp only [← Complex.re_sum]
  rw [sum_directHullWeight hJ]

/-- **`lem:integrated-picard-hull` on the narrow ellipse.** All coefficient conditions in one
statement: for `C_* ≥ 32`, `1 ≤ ρ ≤ 1.05`, `3h ≤ log 2`, `u ∈ E_ρ(I_ι)`: `u ≠ s`, `ς(u) ≠ 0`,
the weights sum to `ς(u)`, each has positive real part and `|Im| ≤ Re`, the total real part is at
most `2001/6000 < 1/2`, and `|c_u| ≤ 17 |u - s| h`. -/
theorem hull_coefficients_on_ellipse {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {ρ Cstar : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 32 ≤ Cstar)
    (ι : Fin J) {u : ℂ} (hu : u ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ) :
    u ≠ (s : ℂ) ∧ hullTotalWeight s h u ≠ 0 ∧
    (∑ j : Fin J, ∑ r : Fin J, ∑ b : Bool, directHullWeight J s h Cstar ρ ι j r b u =
      hullTotalWeight s h u) ∧
    (∀ j r b, 0 < (directHullWeight J s h Cstar ρ ι j r b u).re ∧
      |(directHullWeight J s h Cstar ρ ι j r b u).im| ≤
        (directHullWeight J s h Cstar ρ ι j r b u).re) ∧
    (∑ j : Fin J, ∑ r : Fin J, ∑ b : Bool, (directHullWeight J s h Cstar ρ ι j r b u).re ≤
      2001 / 6000) ∧
    ‖hullTotalWeight s h u‖ ≤ 2001 / 6000 ∧
    ‖hullEulerOffset s h u‖ ≤ 17 * ‖u - (s : ℂ)‖ * h := by
  obtain ⟨w, hw, hwh, hl, hr, hsw, hus, hua, hςn, hςre, hςim⟩ :=
    hullTotalWeight_on_ellipse s hh h3 hρ hρ' ι hu
  refine ⟨ne_start_of_mem_panelEllipse s hh h3 hρ hρ' ι hu,
    hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3 hρ hρ' ι hu,
    sum_directHullWeight hJ s h Cstar ρ ι u,
    fun j r b => directHullWeight_sector s hh h3 hρ hρ' hC ι j r b hu, ?_, hςn,
    norm_hullEulerOffset_le hh h3 hus⟩
  obtain ⟨e, hle, -⟩ := sum_re_directHullWeight_le hJ s hh h3 Cstar hρ hρ' ι hu
  rw [e]
  exact hle

/-! ### Real times -/

theorem hullScale_ofReal (s x : ℝ) : hullScale s (x : ℂ) = ((Real.exp (x - s) : ℝ) : ℂ) := by
  unfold hullScale
  rw [← Complex.ofReal_sub, Complex.ofReal_exp]

theorem hullSign_eq_ofReal (b : Bool) : hullSign b = (((if b then 1 else -1 : ℝ)) : ℂ) := by
  cases b <;> simp [hullSign]

/-- At real times `ς(x) = (e^{2(x-s)} - 1)/(e^{6h} - 1)` is real. -/
theorem hullTotalWeight_ofReal (s h x : ℝ) :
    hullTotalWeight s h (x : ℂ) =
      (((Real.exp (x - s)) ^ 2 - 1) / (Real.exp (6 * h) - 1) : ℝ) := by
  unfold hullTotalWeight
  rw [hullScale_ofReal, hullLookAhead_sq_sub_one]
  push_cast
  rfl

/-- **Total weight at real times:** for real `x ∈ [s, s + h]`, `ς(x) ∈ [0, 1/3]` and is real
(`ς(x) ≤ (e^{2h} - 1)/(e^{6h} - 1) = 1/(1 + e^{2h} + e^{4h}) ≤ 1/3`; only `h > 0` is used). -/
theorem hullTotalWeight_real {s h : ℝ} (hh : 0 < h) {x : ℝ} (hx0 : s ≤ x) (hx1 : x ≤ s + h) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 / 3 ∧ hullTotalWeight s h (x : ℂ) = (y : ℂ) := by
  have hD := exp_six_mul_sub_one_pos hh
  refine ⟨((Real.exp (x - s)) ^ 2 - 1) / (Real.exp (6 * h) - 1), ?_, ?_,
    hullTotalWeight_ofReal s h x⟩
  · apply div_nonneg _ hD.le
    have : 1 ≤ Real.exp (x - s) := Real.one_le_exp (by linarith)
    nlinarith
  · rw [div_le_iff₀ hD]
    have h1 := exp_sub_one_le_div_mul (y := 2 * (x - s)) (y₀ := 6 * h) (by linarith)
      (by linarith) (by linarith)
    have h2 : (Real.exp (x - s)) ^ 2 = Real.exp (2 * (x - s)) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h4 : 2 * (x - s) / (6 * h) * (Real.exp (6 * h) - 1) ≤
        1 / 3 * (Real.exp (6 * h) - 1) := by
      apply mul_le_mul_of_nonneg_right _ hD.le
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

/-- **Real times** (`lem:natural-parameter-representation`, last claims). For real `x ∈ I_ι`:
`ς(x) ∈ [0, 1/3]` is real, every weight `ς_{j,r,±}(x)` is a non-negative real number, and the
total mass is `≤ 1/3`. (Only the non-negativity of the individual weights needs `C_* ≥ 32`,
`ρ ≤ 1.05` and `3h ≤ log 2`; the statement on `ς` is `hullTotalWeight_real`, valid for `h > 0`.) -/
theorem hull_real_time {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {ρ Cstar : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 32 ≤ Cstar)
    (ι : Fin J) {x : ℝ} (hx : x ∈ directCoarsePanel J s h ι) :
    (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 / 3 ∧ hullTotalWeight s h (x : ℂ) = (y : ℂ)) ∧
    (∀ j r b, ∃ y : ℝ, 0 ≤ y ∧ directHullWeight J s h Cstar ρ ι j r b (x : ℂ) = (y : ℂ)) ∧
    (∑ j : Fin J, ∑ r : Fin J, ∑ b : Bool,
      (directHullWeight J s h Cstar ρ ι j r b (x : ℂ)).re ≤ 1 / 3) := by
  obtain ⟨w, hw, hwh, hl, hr⟩ := directCoarsePanel_geometry J s hh ι
  have hx' : s + w ≤ x ∧ x ≤ s + w + w := by
    have := hx
    unfold directCoarsePanel at this
    rw [hl, hr] at this
    exact this
  have hςreal := hullTotalWeight_real (s := s) hh (x := x) (by linarith) (by linarith)
  have hellip : (x : ℂ) ∈ panelEllipse (directCoarseEndpoint J s h ι.castSucc)
      (directCoarseEndpoint J s h ι.succ) ρ := by
    apply ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh ι)) hρ
    exact hx
  refine ⟨hςreal, ?_, ?_⟩
  · intro j r b
    obtain ⟨y, hy0, hy1, hyς⟩ := hςreal
    obtain ⟨hre, -⟩ := directHullWeight_sector s hh h3 hρ hρ' hC ι j r b hellip
    have hreal : directHullWeight J s h Cstar ρ ι j r b (x : ℂ) =
        (((y / (2 * ((J * J : ℕ) : ℝ))) *
          (1 + (if b then 1 else -1 : ℝ) *
            (Real.exp (x - s) * integratedChebyshevBasisReal J s h ι j r x /
              (y * Real.exp (3 * h) * (h * Cstar * ρ ^ (r : ℕ))))) : ℝ) : ℂ) := by
      unfold directHullWeight
      rw [hyς, hullScale_ofReal, hullLookAhead_eq, integratedChebyshevBasis_ofReal,
        hullSign_eq_ofReal]
      push_cast
      rfl
    refine ⟨_, ?_, hreal⟩
    rw [hreal, Complex.ofReal_re] at hre
    exact hre.le
  · obtain ⟨e, -, -⟩ := sum_re_directHullWeight_le hJ s hh h3 Cstar hρ hρ' ι hellip
    rw [e]
    obtain ⟨y, hy0, hy1, hyς⟩ := hςreal
    rw [hyς, Complex.ofReal_re]
    exact hy1

/-! ### Analyticity of the weights and the parameters `ρ_*`, `ρ_J` -/

theorem differentiable_integratedChebyshevBasis (J : ℕ) (s h : ℝ) (ι j : Fin J) (r : ℕ) :
    Differentiable ℂ (integratedChebyshevBasis J s h ι j r) := by
  unfold integratedChebyshevBasis
  split_ifs
  · exact differentiable_const _
  · exact Polynomial.differentiable _
  · exact differentiable_const _

theorem differentiable_hullScale (s : ℝ) : Differentiable ℂ (hullScale s) := by
  unfold hullScale
  fun_prop

theorem differentiable_hullTotalWeight (s h : ℝ) : Differentiable ℂ (hullTotalWeight s h) := by
  unfold hullTotalWeight
  exact ((differentiable_hullScale s).pow 2 |>.sub_const 1).div_const _

/-- The weight with the factor `ς(u)` cancelled: `ς_{j,r,±} = (ς + ± v K/(v₁ h C_* ρ^r))/(2J²)`.
This is an entire function of `u`; it agrees with `directHullWeight` wherever `ς(u) ≠ 0`, in
particular on every ellipse `E_ρ(I_ι)` that avoids `s`. -/
def directHullWeightEntire (J : ℕ) (s h Cstar ρ : ℝ) (ι j r : Fin J) (b : Bool) (u : ℂ) : ℂ :=
  (hullTotalWeight s h u + hullSign b * (hullScale s u * integratedChebyshevBasis J s h ι j r u /
      (hullLookAhead h * ((h * Cstar * ρ ^ (r : ℕ) : ℝ) : ℂ)))) / (2 * ((J * J : ℕ) : ℂ))

theorem directHullWeight_eq_entire {J : ℕ} {s h Cstar ρ : ℝ} {ι j r : Fin J} {b : Bool} {u : ℂ}
    (hς : hullTotalWeight s h u ≠ 0) :
    directHullWeight J s h Cstar ρ ι j r b u = directHullWeightEntire J s h Cstar ρ ι j r b u := by
  unfold directHullWeight directHullWeightEntire
  field_simp

/-- **Analytic coefficients.** Every weight is (the restriction of) an entire function of `u`. -/
theorem differentiable_directHullWeightEntire (J : ℕ) (s h Cstar ρ : ℝ) (ι j r : Fin J)
    (b : Bool) : Differentiable ℂ (directHullWeightEntire J s h Cstar ρ ι j r b) := by
  unfold directHullWeightEntire
  refine Differentiable.div_const (Differentiable.add (differentiable_hullTotalWeight s h) ?_) _
  exact (((differentiable_hullScale s).mul
    (differentiable_integratedChebyshevBasis J s h ι j r)).div_const _).const_mul _

/-- `ρ_* = 1.04` is in the range `[1, 1.05]` of the geometry. -/
theorem rhoStar_range : (1 : ℝ) ≤ 26 / 25 ∧ (26 / 25 : ℝ) ≤ 21 / 20 := by norm_num

/-- `ρ_J = 1 + c_ρ/J` is in the range `[1, 1.05]` whenever `0 ≤ c_ρ ≤ J/20`. -/
theorem rhoJ_range {cρ : ℝ} {J : ℕ} (hJ : 0 < J) (h0 : 0 ≤ cρ) (h1 : cρ ≤ J / 20) :
    1 ≤ 1 + cρ / J ∧ 1 + cρ / J ≤ 21 / 20 := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨by have := div_nonneg h0 hJ'.le; linarith, ?_⟩
  have : cρ / J ≤ 1 / 20 := by rw [div_le_iff₀ hJ']; linarith
  linarith

end SqrtDiffusion.Predictor
