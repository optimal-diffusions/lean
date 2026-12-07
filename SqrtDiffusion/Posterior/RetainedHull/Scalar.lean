import SqrtDiffusion.Predictor.HullGeometry
import SqrtDiffusion.Predictor.Retained.Operator

/-!
# Scalar hull weights of the retained construction at a generic ellipse parameter

The weights `ς_{r,±}(u) = ς(u)/(2J) (1 ± T_r(x_ι(u))/(C_* ρ^r))` of `eq:natural-parameter-coefficients`
(proof of `lem:natural-parameter-representation`, manuscript snapshot `main_upper_v2.tex`), for the
retained nested construction (normalized/interpolated reference construction of
`eq:picard-update`, `ω_u = sinh(u - s)`, `eq:reference-auxiliary-points`) at an arbitrary ellipse
parameter `ρ` (the instances `ρ_J` and `ρ_*` of the lemma are `1 ≤ ρ ≤ 21/20`).

Here `J = N + 1` is the number of Chebyshev coefficients per subinterval, `I_ι = [a, b]` is an
interpolation subinterval and `x_ι(u) = panelCoordinateC a b u` is its affine map.

Contents.
* `retainedHullWeight` and the relation `ς v₁ ω_{u₊} = v_u ω_u` (`ω_{u₊} = sinh(3h)`) that converts
  the retained weights to the generic weights `hullWeight` of `Posterior/HullExponent.lean`;
* the weights sum to `ς(u)`;
* geometry of the ellipse of a retained subinterval (`τ_ι = a - s`, width `w ≤ τ_ι`, `b - s ≤ h`);
* sector, cap and non-negativity (`eq:interpolation-coefficients`) on `E_ρ(I_ι)`, explicit constants:
  `C_* ≥ 4`, `1 ≤ ρ ≤ 21/20`, `0 < h`, `3h ≤ log 2`; every weight has `0 < Re`, `|Im| ≤ Re`, the total
  real part is `≤ 2001/6000 < 1/2`; real times give non-negative weights of total mass `≤ 1/3`;
* the weights are entire in `u`.
-/

noncomputable section

open Set Polynomial
open scoped BigOperators

namespace SqrtDiffusion.Predictor

/-! ### The weights -/

/-- The weight `ς_{r,±}(u) = ς(u)/(2J) (1 ± T_r(x_ι(u))/(C_* ρ^r))` with `J = N + 1`
(`eq:natural-parameter-coefficients`), on the subinterval `[a, b]`. -/
def retainedHullWeight (N : ℕ) (s h Cstar ρ a b : ℝ) (r : Fin (N + 1)) (σ : Bool) (u : ℂ) : ℂ :=
  hullTotalWeight s h u / (2 * ((N + 1 : ℕ) : ℂ)) *
    (1 + hullSign σ *
      ((Chebyshev.T ℂ ((r : ℕ) : ℤ)).eval (panelCoordinateC a b u) /
        (((Cstar * ρ ^ (r : ℕ) : ℝ)) : ℂ)))

/-- `v ω_u = (v² - 1)/2` for `v = e^ζ`, `ω = sinh ζ`. -/
theorem retainedHull_exp_mul_sinh (ζ : ℂ) :
    Complex.exp ζ * Complex.sinh ζ = (Complex.exp ζ ^ 2 - 1) / 2 := by
  have h1 : Complex.exp ζ * Complex.exp (-ζ) = 1 := by rw [← Complex.exp_add]; simp
  rw [Complex.sinh]
  have h2 : Complex.exp ζ ^ 2 = Complex.exp ζ * Complex.exp ζ := sq _
  rw [h2]
  linear_combination (-1 / 2 : ℂ) * h1

theorem retainedHull_ofReal_sinh (h : ℝ) :
    ((Real.sinh (3 * h) : ℝ) : ℂ) = Complex.sinh (((3 * h : ℝ)) : ℂ) :=
  Complex.ofReal_sinh _

/-- `v₁ ω_{u₊} = (v₁² - 1)/2`, with `v₁ = e^{3h}` and `ω_{u₊} = sinh(3h)`. -/
theorem retainedHull_lookAhead_mul_sinh (h : ℝ) :
    hullLookAhead h * ((Real.sinh (3 * h) : ℝ) : ℂ) = (hullLookAhead h ^ 2 - 1) / 2 := by
  rw [retainedHull_ofReal_sinh]
  exact retainedHull_exp_mul_sinh _

/-- **The `ω`-normalization** `ς(u) v₁ ω_{u₊} = v_u ω_u` (manuscript:
`ς(u) v₁ ω_{u₊} = v_u ω_u = (v_u² - 1)/2`). -/
theorem retainedHull_totalWeight_mul_omega {s h : ℝ} (hh : 0 < h) (u : ℂ) :
    hullTotalWeight s h u * hullLookAhead h * ((Real.sinh (3 * h) : ℝ) : ℂ) =
      hullScale s u * Complex.sinh (u - (s : ℂ)) := by
  have hne := hullLookAhead_sq_sub_one_ne_zero hh
  have h1 := retainedHull_lookAhead_mul_sinh h
  have h2 : hullScale s u * Complex.sinh (u - (s : ℂ)) = (hullScale s u ^ 2 - 1) / 2 :=
    retainedHull_exp_mul_sinh _
  rw [mul_assoc, h1, h2]
  unfold hullTotalWeight
  field_simp

theorem retainedHull_sinh_three_ne_zero {h : ℝ} (hh : 0 < h) : Real.sinh (3 * h) ≠ 0 :=
  (Real.sinh_pos_iff.mpr (by linarith)).ne'

/-- The quadratic component: `1 + ς(u)(v₁² - 1) = v_u²`. -/
theorem retainedHull_quadratic_component {s h : ℝ} (hh : 0 < h) (u : ℂ) :
    1 + hullTotalWeight s h u * (hullLookAhead h ^ 2 - 1) = hullScale s u ^ 2 := by
  rw [hullTotalWeight_mul_sub_one hh]; ring

/-! ### The weights sum to `ς(u)` and are entire -/

theorem retainedHull_sum_bool (N : ℕ) (s h Cstar ρ a b : ℝ) (r : Fin (N + 1)) (u : ℂ) :
    ∑ σ : Bool, retainedHullWeight N s h Cstar ρ a b r σ u =
      hullTotalWeight s h u / ((N + 1 : ℕ) : ℂ) := by
  have hN : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  rw [Fintype.sum_bool]
  simp only [retainedHullWeight, hullSign, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- **The weights sum to `ς(u)`.** -/
theorem sum_retainedHullWeight (N : ℕ) (s h Cstar ρ a b : ℝ) (u : ℂ) :
    ∑ r : Fin (N + 1), ∑ σ : Bool, retainedHullWeight N s h Cstar ρ a b r σ u =
      hullTotalWeight s h u := by
  have hN : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  simp only [retainedHull_sum_bool, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **Analytic coefficients.** Every retained hull weight is an entire function of `u`
(it is a polynomial in `u` and `e^u` times constants; no division by `ς`). -/
theorem differentiable_retainedHullWeight (N : ℕ) (s h Cstar ρ a b : ℝ) (r : Fin (N + 1))
    (σ : Bool) : Differentiable ℂ (retainedHullWeight N s h Cstar ρ a b r σ) := by
  unfold retainedHullWeight
  refine Differentiable.mul ((differentiable_hullTotalWeight s h).div_const _) ?_
  refine Differentiable.const_add _ (Differentiable.const_mul ?_ _)
  refine Differentiable.div_const ?_ _
  have hp : Differentiable ℂ (fun u : ℂ => (Polynomial.eval u
      ((Chebyshev.T ℂ ((r : ℕ) : ℤ)).comp (Polynomial.C (2 / ((b - a : ℝ) : ℂ)) * Polynomial.X +
        Polynomial.C (-(2 * (a : ℂ)) / ((b - a : ℝ) : ℂ) - 1))))) := Polynomial.differentiable _
  have hq : (fun u : ℂ => (Chebyshev.T ℂ ((r : ℕ) : ℤ)).eval (panelCoordinateC a b u)) =
      fun u : ℂ => (Polynomial.eval u
      ((Chebyshev.T ℂ ((r : ℕ) : ℤ)).comp (Polynomial.C (2 / ((b - a : ℝ) : ℂ)) * Polynomial.X +
        Polynomial.C (-(2 * (a : ℂ)) / ((b - a : ℝ) : ℂ) - 1)))) := by
    funext u
    rw [Polynomial.eval_comp]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      panelCoordinateC]
    ring
  rw [hq]
  exact hp

/-! ### Geometry of the ellipse of a retained subinterval -/

/-- **Displacements on a narrow ellipse of a retained subinterval.**  The subinterval is
`[s + τ, s + τ + w]` with `0 < w ≤ τ` (the geometric mesh has `τ_{ι+1} - τ_ι ≤ τ_ι`) and
`τ + w ≤ h`.  For `u ∈ E_ρ(I)`, `1 ≤ ρ ≤ 1.05`: `Re(u - s) ≥ 0.999 τ` (the ellipse avoids `s`),
`|Im(u - s)| ≤ Re(u - s)/19`, `|u - s| ≤ 1.0005 h`, `|u - (s + τ)| ≤ 1.001 w`. -/
theorem retainedHull_ellipse_displacement {s τ w h ρ : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hwτ : w ≤ τ)
    (hτw : τ + w ≤ h) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) {u : ℂ}
    (hu : u ∈ panelEllipse (s + τ) (s + τ + w) ρ) :
    999 / 1000 * τ ≤ (u - (s : ℂ)).re ∧ |(u - (s : ℂ)).im| ≤ (u - (s : ℂ)).re / 19 ∧
      ‖u - (s : ℂ)‖ ≤ 2001 / 2000 * h ∧ ‖u - (((s + τ : ℝ)) : ℂ)‖ ≤ 1001 / 1000 * w := by
  obtain ⟨g1, g2, g3⟩ := panelEllipse_geometry (a := s + τ) hw hρ hρ' hu
  have hre : 999 / 1000 * τ ≤ (u - (s : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  refine ⟨hre, ?_, ?_, g3⟩
  · simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hre ⊢
    calc |u.im| ≤ w / 20 := g2
      _ ≤ (u.re - s) / 19 := by linarith
  · have h1 : ‖u - (s : ℂ)‖ ≤ ‖u - (((s + τ : ℝ)) : ℂ)‖ + ‖(((s + τ : ℝ)) : ℂ) - (s : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub u _ _
    have e : ‖(((s + τ : ℝ)) : ℂ) - (s : ℂ)‖ = τ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      ring
    linarith

/-- **`ς` and `c_u` on a narrow ellipse of a retained subinterval**: the ellipse avoids `s`,
`ς(u) ≠ 0`, `|ς(u)| ≤ 2001/6000 < 1/2`, `Re ς(u) ≥ 0.999 τ/(7h)`, `|Im ς(u)| ≤ Re ς(u)/9`,
and `|c_u| ≤ 17 |u - s| h`.  Needs `0 < h` and `3h ≤ log 2`. -/
theorem retainedHull_totalWeight_on_ellipse {s τ w h ρ : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hτ : 0 < τ) (hw : 0 < w) (hwτ : w ≤ τ) (hτw : τ + w ≤ h)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) {u : ℂ} (hu : u ∈ panelEllipse (s + τ) (s + τ + w) ρ) :
    u ≠ (s : ℂ) ∧ hullTotalWeight s h u ≠ 0 ∧ ‖hullTotalWeight s h u‖ ≤ 2001 / 6000 ∧
      999 / 7000 * (τ / h) ≤ (hullTotalWeight s h u).re ∧
      |(hullTotalWeight s h u).im| ≤ (hullTotalWeight s h u).re / 9 ∧
      ‖hullEulerOffset s h u‖ ≤ 17 * ‖u - (s : ℂ)‖ * h := by
  obtain ⟨hre, him, hnorm, -⟩ := retainedHull_ellipse_displacement hτ hw hwτ hτw hρ hρ' hu
  have hX : 0 < (u - (s : ℂ)).re := by linarith
  obtain ⟨b1, b2, b3⟩ := totalWeight_bounds (ζ := u - (s : ℂ)) (ς := hullTotalWeight s h u)
    hh h3 hX him hnorm rfl
  have hlow : 999 / 7000 * (τ / h) ≤ (hullTotalWeight s h u).re := by
    refine le_trans ?_ b2
    calc 999 / 7000 * (τ / h) = (999 / 1000 * τ) / (7 * h) := by field_simp; ring
      _ ≤ (u - (s : ℂ)).re / (7 * h) := div_le_div_of_nonneg_right hre (by positivity)
  have hpos : 0 < (hullTotalWeight s h u).re := lt_of_lt_of_le (by positivity) hlow
  refine ⟨?_, ?_, b1, hlow, b3, norm_hullEulerOffset_le hh h3 hnorm⟩
  · intro heq
    rw [heq, sub_self, Complex.zero_re] at hX
    exact lt_irrefl _ hX
  · intro h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos

/-! ### Sector, cap and non-negativity -/

/-- `|T_r(x_ι(u))/(C_* ρ^r)| ≤ 1/C_*` on `E_ρ([a,b])` (`|T_r| ≤ ρ^r`). -/
theorem norm_retainedHull_ratio_le {a b Cstar ρ : ℝ} (hab : a < b) (hC : 0 < Cstar) (hρ : 1 ≤ ρ)
    {u : ℂ} (hu : u ∈ panelEllipse a b ρ) (r : ℕ) :
    ‖(Chebyshev.T ℂ (r : ℤ)).eval (panelCoordinateC a b u) / (((Cstar * ρ ^ r : ℝ)) : ℂ)‖ ≤
      1 / Cstar := by
  have hρ0 : 0 < ρ := by linarith
  have hT := norm_eval_T_panelCoordinateC_le hab hu r
  have hpos : 0 < Cstar * ρ ^ r := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos]
  calc ‖(Chebyshev.T ℂ (r : ℤ)).eval (panelCoordinateC a b u)‖ ≤ ρ ^ r := hT
    _ = 1 / Cstar * (Cstar * ρ ^ r) := by field_simp

/-- **Sector condition for every weight on the narrow ellipse of a retained subinterval**
(`eq:interpolation-coefficients`): for `C_* ≥ 4`, `1 ≤ ρ ≤ 1.05`, `3h ≤ log 2`, every weight
`ς_{r,±}(u)`, `u ∈ E_ρ(I)`, has `Re > 0` and `|Im| ≤ Re`. -/
theorem retainedHullWeight_sector {N : ℕ} {s h Cstar ρ τ w : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hτ : 0 < τ) (hw : 0 < w) (hwτ : w ≤ τ) (hτw : τ + w ≤ h)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (r : Fin (N + 1)) (σ : Bool) {u : ℂ}
    (hu : u ∈ panelEllipse (s + τ) (s + τ + w) ρ) :
    0 < (retainedHullWeight N s h Cstar ρ (s + τ) (s + τ + w) r σ u).re ∧
      |(retainedHullWeight N s h Cstar ρ (s + τ) (s + τ + w) r σ u).im| ≤
        (retainedHullWeight N s h Cstar ρ (s + τ) (s + τ + w) r σ u).re := by
  obtain ⟨-, -, -, hςre, hςim, -⟩ :=
    retainedHull_totalWeight_on_ellipse hh h3 hτ hw hwτ hτw hρ hρ' hu
  have hCpos : 0 < Cstar := by linarith
  have hab : s + τ < s + τ + w := by linarith
  have hR := norm_retainedHull_ratio_le hab hCpos hρ hu (r : ℕ)
  have hR' : ‖hullSign σ * ((Chebyshev.T ℂ ((r : ℕ) : ℤ)).eval (panelCoordinateC (s + τ) (s + τ + w) u) /
      (((Cstar * ρ ^ (r : ℕ) : ℝ)) : ℂ))‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_hullSign, one_mul]
    refine hR.trans ?_
    rw [div_le_iff₀ hCpos]
    linarith
  have hςre0 : 0 < (hullTotalWeight s h u).re := lt_of_lt_of_le (by positivity) hςre
  have hc : (2 : ℂ) * ((N + 1 : ℕ) : ℂ) = ((2 * ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hcpos : 0 < 2 * ((N + 1 : ℕ) : ℝ) := by positivity
  unfold retainedHullWeight
  rw [hc]
  exact sector_mul_aux hcpos hςre0 hςim hR'

/-- **Cap on the total real part.**  `∑ Re ς_{r,±}(u) = Re ς(u) ≤ 2001/6000 < 1/2`. -/
theorem sum_re_retainedHullWeight_le {N : ℕ} {s h Cstar ρ τ w : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hτ : 0 < τ) (hw : 0 < w) (hwτ : w ≤ τ) (hτw : τ + w ≤ h)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) {u : ℂ} (hu : u ∈ panelEllipse (s + τ) (s + τ + w) ρ) :
    ∑ r : Fin (N + 1), ∑ σ : Bool,
        (retainedHullWeight N s h Cstar ρ (s + τ) (s + τ + w) r σ u).re = (hullTotalWeight s h u).re ∧
      (hullTotalWeight s h u).re ≤ 2001 / 6000 ∧ (2001 / 6000 : ℝ) < 1 / 2 := by
  obtain ⟨-, -, hςn, -⟩ := retainedHull_totalWeight_on_ellipse hh h3 hτ hw hwτ hτw hρ hρ' hu
  refine ⟨?_, ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hςn, by norm_num⟩
  simp only [← Complex.re_sum]
  rw [sum_retainedHullWeight]

/-- **`lem:natural-parameter-representation`, coefficient part, on the narrow ellipse.**  For
`C_* ≥ 4`, `1 ≤ ρ ≤ 1.05`, `3h ≤ log 2`, `u ∈ E_ρ([s+τ, s+τ+w])` with `0 < w ≤ τ`, `τ + w ≤ h`:
`u ≠ s`, `ς(u) ≠ 0`, the weights sum to `ς(u)`, each has positive real part and `|Im| ≤ Re`,
the total real part is `≤ 2001/6000 < 1/2`, `|ς(u)| ≤ 2001/6000`, `|c_u| ≤ 17 |u - s| h`. -/
theorem retainedHull_coefficients_on_ellipse {N : ℕ} {s h Cstar ρ τ w : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hτ : 0 < τ) (hw : 0 < w) (hwτ : w ≤ τ) (hτw : τ + w ≤ h)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) {u : ℂ}
    (hu : u ∈ panelEllipse (s + τ) (s + τ + w) ρ) :
    u ≠ (s : ℂ) ∧ hullTotalWeight s h u ≠ 0 ∧
      (∑ r : Fin (N + 1), ∑ σ : Bool,
        retainedHullWeight N s h Cstar ρ (s + τ) (s + τ + w) r σ u = hullTotalWeight s h u) ∧
      (∀ r σ, 0 < (retainedHullWeight N s h Cstar ρ (s + τ) (s + τ + w) r σ u).re ∧
        |(retainedHullWeight N s h Cstar ρ (s + τ) (s + τ + w) r σ u).im| ≤
          (retainedHullWeight N s h Cstar ρ (s + τ) (s + τ + w) r σ u).re) ∧
      (∑ r : Fin (N + 1), ∑ σ : Bool,
        (retainedHullWeight N s h Cstar ρ (s + τ) (s + τ + w) r σ u).re ≤ 2001 / 6000) ∧
      ‖hullTotalWeight s h u‖ ≤ 2001 / 6000 ∧
      ‖hullEulerOffset s h u‖ ≤ 17 * ‖u - (s : ℂ)‖ * h := by
  obtain ⟨hne, hς, hςn, -, -, hc⟩ :=
    retainedHull_totalWeight_on_ellipse hh h3 hτ hw hwτ hτw hρ hρ' hu
  refine ⟨hne, hς, sum_retainedHullWeight N s h Cstar ρ _ _ u,
    fun r σ => retainedHullWeight_sector hh h3 hτ hw hwτ hτw hρ hρ' hC r σ hu, ?_, hςn, hc⟩
  obtain ⟨e, hle, -⟩ := sum_re_retainedHullWeight_le (N := N) (Cstar := Cstar) hh h3 hτ hw hwτ
    hτw hρ hρ' hu
  rw [e]
  exact hle

/-! ### Real times -/

/-- For real `u > s`, `ς(u) ≠ 0`. -/
theorem retainedHull_totalWeight_ne_zero_of_real {s h : ℝ} (hh : 0 < h) {u : ℝ} (hu : s < u) :
    hullTotalWeight s h (u : ℂ) ≠ 0 := by
  rw [hullTotalWeight_ofReal]
  have hD := exp_six_mul_sub_one_pos hh
  have h1 : 1 < Real.exp (u - s) := by
    have := Real.add_one_lt_exp (x := u - s) (ne_of_gt (sub_pos.mpr hu))
    linarith
  have : 0 < ((Real.exp (u - s)) ^ 2 - 1) / (Real.exp (6 * h) - 1) :=
    div_pos (by nlinarith) hD
  exact_mod_cast this.ne'

theorem retainedHull_panelCoordinateC_ofReal (r : ℕ) (a b x : ℝ) :
    (Chebyshev.T ℂ ((r : ℕ) : ℤ)).eval (panelCoordinateC a b (x : ℂ)) =
      (((Chebyshev.T ℝ ((r : ℕ) : ℤ)).eval (panelCoordinate a b x) : ℝ) : ℂ) := by
  rw [panelCoordinateC_ofReal, Chebyshev.complex_ofReal_eval_T]

/-- **Real times** (`lem:natural-parameter-representation`, last claims).  For real `x ∈ [a, b]`
with `s ≤ a`, `b ≤ s + h`: `ς(x) ∈ [0, 1/3]` is real, every weight is a non-negative real number
(this needs only `C_* ≥ 1`, `ρ ≥ 1`), and the total real part is at most `1/3`. -/
theorem retainedHull_real_time {N : ℕ} {s h Cstar ρ a b : ℝ} (hh : 0 < h) (hab : a < b)
    (hsa : s ≤ a) (hbh : b ≤ s + h) (hC : 1 ≤ Cstar) (hρ : 1 ≤ ρ) {x : ℝ} (hx : x ∈ Icc a b) :
    (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 / 3 ∧ hullTotalWeight s h (x : ℂ) = (y : ℂ)) ∧
      (∀ r σ, ∃ y : ℝ, 0 ≤ y ∧ retainedHullWeight N s h Cstar ρ a b r σ (x : ℂ) = (y : ℂ)) ∧
      (∑ r : Fin (N + 1), ∑ σ : Bool, (retainedHullWeight N s h Cstar ρ a b r σ (x : ℂ)).re ≤
        1 / 3) := by
  have hςreal := hullTotalWeight_real (s := s) hh (x := x) (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨y, hy0, hy1, hyς⟩ := hςreal
  refine ⟨⟨y, hy0, hy1, hyς⟩, ?_, ?_⟩
  · intro r σ
    have hρ0 : 0 < ρ := by linarith
    have hCρ : 1 ≤ Cstar * ρ ^ (r : ℕ) := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ Cstar * ρ ^ (r : ℕ) := mul_le_mul hC (one_le_pow₀ hρ) zero_le_one (by linarith)
    have hCρ0 : 0 < Cstar * ρ ^ (r : ℕ) := by linarith
    have hTle : |(Chebyshev.T ℝ ((r : ℕ) : ℤ)).eval (panelCoordinate a b x)| ≤ 1 :=
      Chebyshev.abs_eval_T_real_le_one _ (abs_panelCoordinate_le_one hab hx)
    set T := (Chebyshev.T ℝ ((r : ℕ) : ℤ)).eval (panelCoordinate a b x) with hT
    have hq : |T / (Cstar * ρ ^ (r : ℕ))| ≤ 1 := by
      rw [abs_div, abs_of_pos hCρ0, div_le_one hCρ0]
      exact hTle.trans hCρ
    have hnn : 0 ≤ 1 + (if σ then (1 : ℝ) else -1) * (T / (Cstar * ρ ^ (r : ℕ))) := by
      have := abs_le.mp hq
      cases σ <;> simp <;> linarith
    refine ⟨y / (2 * ((N + 1 : ℕ) : ℝ)) *
      (1 + (if σ then (1 : ℝ) else -1) * (T / (Cstar * ρ ^ (r : ℕ)))), ?_, ?_⟩
    · exact mul_nonneg (div_nonneg hy0 (by positivity)) hnn
    · unfold retainedHullWeight
      rw [hyς, retainedHull_panelCoordinateC_ofReal (r : ℕ), hullSign_eq_ofReal]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_ofNat, Complex.ofReal_natCast]
      rfl
  · have hsum : ∑ r : Fin (N + 1), ∑ σ : Bool,
        (retainedHullWeight N s h Cstar ρ a b r σ (x : ℂ)).re = (hullTotalWeight s h (x : ℂ)).re := by
      simp only [← Complex.re_sum]
      rw [sum_retainedHullWeight]
    rw [hsum, hyς, Complex.ofReal_re]
    exact hy1

end SqrtDiffusion.Predictor
