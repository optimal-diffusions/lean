import SqrtDiffusion.Predictor.Retained.Bounds
import SqrtDiffusion.Predictor.DirectOperatorBounds

/-!
# Geometry of the retained ellipses `E_ρ(I_ι)` and the complex zero of `ω_u = sinh(u - s)`

Complex hyperbolic estimates and the geometric fact stated at the end of
`sec:picard-details`: *the geometric widths keep the complex neighbourhoods used in the analysis
away from the zero of `ω_{s+τ} = sinh τ` at `τ = 0`*.

For the retained breakpoint chain `x_0 < … < x_M` (`RetainedMeshHyp`), every point `z` of the
Bernstein ellipse `E_ρ(I_ι)`, `1 ≤ ρ ≤ 2` (in particular `ρ_J = 1 + c_ρ/J` with `0 ≤ c_ρ ≤ 2` and
`ρ_* = 26/25`), satisfies

`(3/4) τ_ι ≤ ‖z - s‖ ≤ 3 τ_ι`,  `τ_ι = x_ι - s`,

and, once `‖z - s‖ ≤ 1`, `(5/6)‖z - s‖ ≤ ‖sinh(z - s)‖ ≤ e‖z - s‖`.  Hence `|ω_z| ≍ |z - s| ≍ τ_ι`
on the ellipse and `ω` has no zero there.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

/-! ### Complex hyperbolic estimates -/

/-- `‖sinh w‖² = sinh²(Re w) + sin²(Im w)`. -/
theorem retainedC_normSq_sinh (w : ℂ) :
    ‖Complex.sinh w‖ ^ 2 = Real.sinh w.re ^ 2 + Real.sin w.im ^ 2 := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have h1 : Complex.sinh w = ((Real.sinh w.re * Real.cos w.im : ℝ) : ℂ) +
      ((Real.cosh w.re * Real.sin w.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [hw]
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    push_cast
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
  have := Real.cosh_sq w.re
  have := Real.sin_sq_add_cos_sq w.im
  nlinarith

theorem retainedC_sq_norm_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- `‖sinh w‖ ≤ ‖w‖ e^{‖w‖}`. -/
theorem retainedC_norm_sinh_le (w : ℂ) : ‖Complex.sinh w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h1 : Real.sinh w.re ^ 2 ≤ w.re ^ 2 * Real.exp ‖w‖ ^ 2 := by
    have h2 := retained_sinh_le_mul_exp (abs_nonneg w.re)
    have h3 : Real.sinh w.re ^ 2 = Real.sinh |w.re| ^ 2 := by
      rw [← Real.abs_sinh, sq_abs]
    rw [h3]
    have h4 : Real.sinh |w.re| ≤ |w.re| * Real.exp ‖w‖ :=
      h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (abs_nonneg _))
    have h5 : 0 ≤ Real.sinh |w.re| := Real.sinh_nonneg_iff.mpr (abs_nonneg _)
    calc Real.sinh |w.re| ^ 2 ≤ (|w.re| * Real.exp ‖w‖) ^ 2 := pow_le_pow_left₀ h5 h4 2
      _ = w.re ^ 2 * Real.exp ‖w‖ ^ 2 := by rw [mul_pow, sq_abs]
  have h6 : Real.sin w.im ^ 2 ≤ w.im ^ 2 := by
    have := Real.abs_sin_le_abs (x := w.im)
    calc Real.sin w.im ^ 2 = |Real.sin w.im| ^ 2 := (sq_abs _).symm
      _ ≤ |w.im| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = w.im ^ 2 := sq_abs _
  have he1 : 1 ≤ Real.exp ‖w‖ ^ 2 := by
    have := Real.one_le_exp (norm_nonneg w)
    nlinarith
  have hsq : ‖Complex.sinh w‖ ^ 2 ≤ (‖w‖ * Real.exp ‖w‖) ^ 2 := by
    rw [retainedC_normSq_sinh, mul_pow, retainedC_sq_norm_eq]
    nlinarith [sq_nonneg w.im]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- `‖sinh w‖ ≤ e ‖w‖` for `‖w‖ ≤ 1`. -/
theorem retainedC_norm_sinh_le_exp_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sinh w‖ ≤ Real.exp 1 * ‖w‖ := by
  refine (retainedC_norm_sinh_le w).trans ?_
  have := Real.exp_le_exp.mpr hw
  nlinarith [norm_nonneg w]

/-- `|sin y| ≥ (5/6) |y|` for `|y| ≤ 1`. -/
theorem retainedC_abs_sin_ge {y : ℝ} (hy : |y| ≤ 1) : (5 / 6) * |y| ≤ |Real.sin y| := by
  rcases le_total 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy ⊢
    rcases h0.eq_or_lt with rfl | hpos
    · simp
    · have h1 := Real.sin_gt_sub_cube hpos
      have h2 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by
        have := Real.two_le_pi; linarith)
      rw [abs_of_nonneg h2]
      nlinarith [sq_nonneg y, mul_nonneg h0 (sq_nonneg y)]
  · rw [abs_of_nonpos h0] at hy ⊢
    have hy' : 0 ≤ -y := by linarith
    rcases hy'.eq_or_lt with h00 | hpos
    · have : y = 0 := by linarith
      simp [this]
    · have h1 := Real.sin_gt_sub_cube hpos
      rw [Real.sin_neg] at h1
      have h2 : Real.sin (-y) ≥ 0 := Real.sin_nonneg_of_nonneg_of_le_pi hy' (by
        have := Real.two_le_pi; linarith)
      rw [Real.sin_neg] at h2
      have h3 : Real.sin y ≤ 0 := by linarith
      rw [abs_of_nonpos h3]
      nlinarith [sq_nonneg y, mul_nonneg hy' (sq_nonneg y)]

/-- `‖sinh w‖ ≥ (5/6) ‖w‖` for `‖w‖ ≤ 1`. -/
theorem retainedC_norm_sinh_ge {w : ℂ} (hw : ‖w‖ ≤ 1) : (5 / 6) * ‖w‖ ≤ ‖Complex.sinh w‖ := by
  have him : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
  have h1 : w.re ^ 2 ≤ Real.sinh w.re ^ 2 := by
    have h2 : |w.re| ≤ Real.sinh |w.re| := retained_self_le_sinh (abs_nonneg _)
    have h3 : Real.sinh w.re ^ 2 = Real.sinh |w.re| ^ 2 := by rw [← Real.abs_sinh, sq_abs]
    rw [h3]
    calc w.re ^ 2 = |w.re| ^ 2 := (sq_abs _).symm
      _ ≤ Real.sinh |w.re| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h4 : (25 / 36) * w.im ^ 2 ≤ Real.sin w.im ^ 2 := by
    have := retainedC_abs_sin_ge him
    have h5 : ((5 / 6) * |w.im|) ^ 2 ≤ |Real.sin w.im| ^ 2 :=
      pow_le_pow_left₀ (by positivity) this 2
    rw [sq_abs, mul_pow, sq_abs] at h5
    nlinarith
  have hsq : ((5 / 6) * ‖w‖) ^ 2 ≤ ‖Complex.sinh w‖ ^ 2 := by
    rw [retainedC_normSq_sinh, mul_pow, retainedC_sq_norm_eq]
    nlinarith [sq_nonneg w.im, sq_nonneg w.re]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

/-- `‖cosh w‖ ≤ e^{‖w‖}`. -/
theorem retainedC_norm_cosh_le (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cosh, norm_div, Complex.norm_two]
  have h1 : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
  have h2 : ‖Complex.exp (-w)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rw [norm_neg]))
  have := norm_add_le (Complex.exp w) (Complex.exp (-w))
  linarith

theorem retainedC_norm_cosh_le_exp_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.cosh w‖ ≤ Real.exp 1 :=
  (retainedC_norm_cosh_le w).trans (Real.exp_le_exp.mpr hw)

/-- `sinh` has no zero in `0 < ‖w‖ ≤ 1`. -/
theorem retainedC_sinh_ne_zero {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ ≤ 1) : Complex.sinh w ≠ 0 := by
  intro h
  have := retainedC_norm_sinh_ge hw
  rw [h, norm_zero] at this
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
  linarith

/-! ### The ellipses of the retained mesh -/

section Mesh

variable {s h : ℝ} {M : ℕ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)

include hm

/-- The widths satisfy `|I_ι| ≤ τ_ι` (the growth condition of the mesh). -/
theorem retainedC_width_le (i : Fin M) : x i.succ - x i.castSucc ≤ x i.castSucc - s := by
  have := hm.grow i
  linarith

/-- `τ_ι = x_ι - s ≤ h`. -/
theorem retainedC_tau_le (i : Fin M) : x i.castSucc - s ≤ h := by
  have h1 : x i.castSucc ≤ x (Fin.last M) := hm.strictMono.monotone (by
    exact Fin.le_last _)
  linarith [hm.last_eq]

theorem retainedC_tau_pos (i : Fin M) : 0 < x i.castSucc - s := by
  have := s_lt_retainedMesh hm i.castSucc
  linarith

/-- **Distance from `s`, below.** For `1 ≤ ρ ≤ 2` and `z ∈ E_ρ(I_ι)`, `(3/4) τ_ι ≤ ‖z - s‖`. -/
theorem retainedC_ellipse_norm_sub_ge {ρ : ℝ} (hρ2 : ρ ≤ 2) (i : Fin M) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    (3 / 4) * (x i.castSucc - s) ≤ ‖z - (s : ℂ)‖ := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_norm_le_eq_panelPoint_of_mem_panelEllipse hz
  have hζ' : ‖ζ‖ ≤ 3 / 2 := by linarith
  have hw := retainedC_width_le hm i
  have hw0 : 0 < x i.succ - x i.castSucc := sub_pos.mpr (retainedMesh_lt hm i)
  have hre : (3 / 4) * (x i.castSucc - s) ≤
      ((((x i.castSucc + x i.succ : ℝ) : ℂ) / 2 +
        (((x i.succ - x i.castSucc : ℝ)) : ℂ) / 2 * ζ - (s : ℂ))).re := by
    have e : ((((x i.castSucc + x i.succ : ℝ) : ℂ) / 2 +
        (((x i.succ - x i.castSucc : ℝ)) : ℂ) / 2 * ζ - (s : ℂ))) =
        (((x i.castSucc + x i.succ) / 2 - s : ℝ) : ℂ) +
          (((x i.succ - x i.castSucc) / 2 : ℝ) : ℂ) * ζ := by push_cast; ring
    rw [e]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    have h1 := Complex.abs_re_le_norm ζ
    have h2 := (abs_le.mp h1).1
    have h3 : -(3 / 2 : ℝ) ≤ ζ.re := by linarith
    nlinarith
  exact hre.trans (Complex.re_le_norm _)

/-- **Distance from `s`, above.** For `1 ≤ ρ ≤ 2` and `z ∈ E_ρ(I_ι)`, `‖z - s‖ ≤ 3 τ_ι`. -/
theorem retainedC_ellipse_norm_sub_le {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (i : Fin M) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖z - (s : ℂ)‖ ≤ 3 * (x i.castSucc - s) := by
  have hab := retainedMesh_lt hm i
  have h1 := norm_sub_left_le_of_mem_panelEllipse hab hρ1 hz
  have hw := retainedC_width_le hm i
  have h2 : ‖z - (s : ℂ)‖ ≤ ‖z - ((x i.castSucc : ℝ) : ℂ)‖ + ‖((x i.castSucc : ℝ) : ℂ) - (s : ℂ)‖ := by
    have := norm_add_le (z - ((x i.castSucc : ℝ) : ℂ)) (((x i.castSucc : ℝ) : ℂ) - (s : ℂ))
    simpa using this
  have h3 : ‖((x i.castSucc : ℝ) : ℂ) - (s : ℂ)‖ = x i.castSucc - s := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (retainedC_tau_pos hm i).le]
  have hρw : ρ * (x i.succ - x i.castSucc) ≤ 2 * (x i.castSucc - s) := by
    have := sub_pos.mpr hab
    nlinarith
  linarith

/-- On the ellipse over `I_ι`, `‖z - s‖ ≤ 3 h`. -/
theorem retainedC_ellipse_norm_sub_le_h {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (i : Fin M) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) : ‖z - (s : ℂ)‖ ≤ 3 * h := by
  have := retainedC_ellipse_norm_sub_le hm hρ1 hρ2 i hz
  have := retainedC_tau_le hm i
  linarith

/-- **The ellipse avoids the zero of `ω`.** If `3h ≤ 1`, `1 ≤ ρ ≤ 2`, `z ∈ E_ρ(I_ι)`, then
`sinh (z - s) ≠ 0`; more precisely `(5/8) τ_ι ≤ ‖sinh(z - s)‖ ≤ 3e τ_ι`. -/
theorem retainedC_ellipse_norm_sinh_ge {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (h3 : 3 * h ≤ 1)
    (i : Fin M) {z : ℂ} (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    (5 / 8) * (x i.castSucc - s) ≤ ‖Complex.sinh (z - (s : ℂ))‖ := by
  have hle := retainedC_ellipse_norm_sub_le_h hm hρ1 hρ2 i hz
  have hge := retainedC_ellipse_norm_sub_ge hm hρ2 i hz
  have := retainedC_norm_sinh_ge (w := z - (s : ℂ)) (by linarith)
  nlinarith

theorem retainedC_ellipse_norm_sinh_le {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (h3 : 3 * h ≤ 1)
    (i : Fin M) {z : ℂ} (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖Complex.sinh (z - (s : ℂ))‖ ≤ Real.exp 1 * ‖z - (s : ℂ)‖ := by
  have hle := retainedC_ellipse_norm_sub_le_h hm hρ1 hρ2 i hz
  exact retainedC_norm_sinh_le_exp_one (by linarith)

theorem retainedC_ellipse_sinh_ne_zero {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (h3 : 3 * h ≤ 1)
    (i : Fin M) {z : ℂ} (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    Complex.sinh (z - (s : ℂ)) ≠ 0 := by
  have := retainedC_ellipse_norm_sinh_ge hm hρ1 hρ2 h3 i hz
  have hpos := retainedC_tau_pos hm i
  intro h0
  rw [h0, norm_zero] at this
  linarith

/-- On the ellipse over `I_ι`, `‖sinh (z - s)‖ ≤ 3 e h` (the manuscript's `|ω_u| ≲ h`). -/
theorem retainedC_ellipse_norm_sinh_le_h {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (h3 : 3 * h ≤ 1)
    (i : Fin M) {z : ℂ} (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖Complex.sinh (z - (s : ℂ))‖ ≤ 3 * Real.exp 1 * h := by
  have h1 := retainedC_ellipse_norm_sinh_le hm hρ1 hρ2 h3 i hz
  have h2 := retainedC_ellipse_norm_sub_le_h hm hρ1 hρ2 i hz
  have := Real.exp_pos 1
  nlinarith

/-- On the ellipse over `I_ι`, `‖sinh (z - s)‖ ≤ (15/2) e |I_ι|` (so `|ω_u| ≲ |I_ι|`). -/
theorem retainedC_ellipse_norm_sinh_le_width {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (h3 : 3 * h ≤ 1)
    (i : Fin M) {z : ℂ} (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖Complex.sinh (z - (s : ℂ))‖ ≤ (15 / 2) * Real.exp 1 * (x i.succ - x i.castSucc) := by
  have h1 := retainedC_ellipse_norm_sinh_le hm hρ1 hρ2 h3 i hz
  have h2 := retainedC_ellipse_norm_sub_le hm hρ1 hρ2 i hz
  have hw := hm.width i
  have := Real.exp_pos 1
  nlinarith

end Mesh

/-- `ρ_J = 1 + c_ρ/J ≤ 2` for `0 ≤ c_ρ ≤ 2` and `J = N + 1 ≥ 2`. -/
theorem retainedC_rhoJ_le_two {N : ℕ} (hN : 0 < N) {cρ : ℝ} (hc : cρ ≤ 2) :
    rhoJ cρ (N + 1) ≤ 2 := by
  unfold rhoJ; push_cast
  have : cρ / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  linarith

theorem retainedC_one_le_rhoStar : (1 : ℝ) ≤ retainedRhoStar := by
  unfold retainedRhoStar; norm_num

theorem retainedC_rhoStar_le_two : retainedRhoStar ≤ 2 := by
  unfold retainedRhoStar; norm_num

theorem retainedC_one_point_zero_four_le_rhoStar : (1.04 : ℝ) ≤ retainedRhoStar := by
  unfold retainedRhoStar; norm_num

end SqrtDiffusion.Predictor
