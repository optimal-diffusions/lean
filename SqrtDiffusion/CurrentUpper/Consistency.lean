import SqrtDiffusion.CurrentUpper.Taylor
import SqrtDiffusion.Predictor.NovemberCausalTaylor
import SqrtDiffusion.Predictor.NovemberCausalWindow

/-! Sharp Taylor estimates for current `lem:consist`.
The local derivative and mesh interfaces are explicit; no polynomial
approximation bound is assumed in place of the required calculation. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Consistency on a square-stencil cell. The interval and radius bounds
are supplied by the earlier-node mesh lemma. The source choices
`B = 2 Creg / t_-`, `R = t_- / C_m`, `C_m ≥ 4 Creg` give `R B ≤ 1/2`. -/
theorem quadratic_consistency_from_derivatives (f : ℝ → E) (r : ℕ)
    {a b s h A B R : ℝ} (hab : a < b) (hs : s ∈ Icc a b) (hh : h ≠ 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hR : 0 ≤ R) (hRB : R * B ≤ 1/2)
    (hf : ContDiffOn ℝ (r+1 : ℕ) f (Icc a b))
    (hder : ∀ y ∈ Icc a b,
      ‖iteratedDerivWithin (r+1) f (Icc a b) y‖ ≤
        A * ((r+1).factorial : ℝ) * B^(r+1))
    (hwindow : ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
      s+h*θ ∈ Icc a b ∧ |s+h*θ-s| ≤ R)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖vectorInterpolate (fun j : Fin (r+1) => s+h*SquareSpaced.node j)
        (fun j => f (s+h*SquareSpaced.node j)) (s+h*θ) - f (s+h*θ)‖ ≤
      24 * A * (1/2 : ℝ)^r := by
  let c := normalizedTaylor f r a b s h
  have hfit : ∀ z ∈ Icc (-((r : ℝ)^2)) 1,
      ‖f (s+h*z) - vectorPolynomialEval c z‖ ≤ A*(1/2 : ℝ)^(r+1) := by
    intro z hz
    obtain ⟨hmem, hdist⟩ := hwindow z hz
    have ht := centered_taylor_remainder_sharp f r hab hs hmem hf hder
    have hmult : B*|s+h*z-s| ≤ 1/2 := by
      exact (mul_le_mul_of_nonneg_left hdist hB).trans (by nlinarith only [hRB])
    have hpow := pow_le_pow_left₀ (mul_nonneg hB (abs_nonneg _)) hmult (r+1)
    have hfac : ((r+1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r+1)
    have hcalc : (A * ((r+1).factorial : ℝ) * B^(r+1)) *
        |s+h*z-s|^(r+1) / ((r+1).factorial : ℝ) = A*(B*|s+h*z-s|)^(r+1) := by
      rw [mul_pow]
      field_simp [hfac]
    rw [hcalc] at ht
    simpa only [c, normalizedTaylor_eval] using
      ht.trans (mul_le_mul_of_nonneg_left hpow hA)
  rw [SquareSpaced.interpolate_affine _ s h θ hh]
  have hi := SquareSpaced.norm_interpolate_error_le_of_polynomial
    (fun z => f (s+h*z)) c hθ0 hθ1 hfit
  refine hi.trans ?_
  rw [pow_succ]
  nlinarith [mul_nonneg hA (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) r)]

/-- The current mesh and the literal `C_m ≥ 4 Creg` condition supply all
Taylor radii. The additional `2 r² ≤ m` is the source earlier-node condition. -/
theorem quadratic_consistency_current_mesh (f : ℝ → E)
    {H : ℝ} (hH : 0 < H) {m J r i : ℕ} (hm : 0 < m) (hr0 : 0 < r)
    (hr : 2*r^2 ≤ m) (hi : m ≤ i) (hiN : i < (J+1)*m)
    {A Creg Cm : ℝ} (hA : 0 ≤ A) (hCreg : 0 ≤ Creg)
    (hCm : 4*Creg ≤ Cm) (hmesh : Cm*(r : ℝ)^2 ≤ m)
    (hf : let T := timeUnit H m J * blockScale (i/m) * (m : ℝ)
      ContDiffOn ℝ (r+1 : ℕ) f (Icc (T/2) H))
    (hder : let T := timeUnit H m J * blockScale (i/m) * (m : ℝ)
      ∀ y ∈ Icc (T/2) H, ‖iteratedDerivWithin (r+1) f (Icc (T/2) H) y‖ ≤
        A*((r+1).factorial : ℝ)*(Creg/y)^(r+1))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let t := elapsedTime H m J i
    let d := elapsedTime H m J (i+1)-t
    ‖vectorInterpolate (fun j : Fin (r+1) => t+d*SquareSpaced.node j)
        (fun j => f (t+d*SquareSpaced.node j)) (t+d*θ) - f (t+d*θ)‖ ≤
      24*A*(1/2 : ℝ)^r := by
  let t := elapsedTime H m J i
  let d := elapsedTime H m J (i+1)-t
  let T := timeUnit H m J * blockScale (i/m) * (m : ℝ)
  obtain ⟨hT, hdm, hw⟩ := square_window_geometry hH hm hr0 hr hi hiN
  change 0 < T at hT
  change d*(m : ℝ) = T at hdm
  have hd : 0 < d := sub_pos.mpr (elapsedTime_lt_succ hH hm J i)
  have hzero : (0 : ℝ) ∈ Icc (-((r : ℝ)^2)) 1 := ⟨by nlinarith, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (-((r : ℝ)^2)) 1 := ⟨by nlinarith, le_rfl⟩
  have hs : t ∈ Icc (T/2) H := by
    constructor
    · simpa [t, d, T] using (hw 0 hzero).1
    · simpa [t, d, T] using (hw 0 hzero).2.1
  have hab : T/2 < H := by
    have hend := (hw 1 hone).2.1
    change t+d*1 ≤ H at hend
    linarith only [hend, hd, hs.1]
  have hRB : ((r : ℝ)^2*d)*(2*Creg/T) ≤ 1/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hT).2
    have hmargin : 4*Creg*(r : ℝ)^2 ≤ m :=
      (mul_le_mul_of_nonneg_right hCm (sq_nonneg _)).trans hmesh
    have hp := mul_le_mul_of_nonneg_right hmargin hd.le
    nlinarith only [hp, hdm]
  have hdB : ∀ y ∈ Icc (T/2) H,
      ‖iteratedDerivWithin (r+1) f (Icc (T/2) H) y‖ ≤
        A*((r+1).factorial : ℝ)*(2*Creg/T)^(r+1) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (half_pos hT) hy.1
    have hb : Creg/y ≤ 2*Creg/T := by
      apply (div_le_div_iff₀ hy0 hT).2
      nlinarith only [mul_le_mul_of_nonneg_left hy.1 hCreg]
    exact (hder y hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hCreg hy0.le) hb _) (by positivity))
  exact quadratic_consistency_from_derivatives f r hab hs hd.ne' hA (by positivity)
    (by positivity) hRB hf hdB
    (fun z hz => ⟨⟨(hw z hz).1, (hw z hz).2.1⟩, (hw z hz).2.2⟩) hθ0 hθ1

omit [CompleteSpace E] in
/-- Startup-block conclusion of current `lem:consist`. The smallness
`ell * eta * h * D ≤ 1` follows from `eq:params` and `sigma * ell ≤ 1`. -/
theorem startup_consistency (f df : ℝ → E) (J : ℕ)
    {h ell D η Creg A τ : ℝ} (hh : 0 < h) (hell : 0 ≤ ell) (hD : 0 ≤ D)
    (hη : 0 < η) (hη1 : η ≤ 1) (hCreg : 0 ≤ Creg) (hA : 0 ≤ A)
    (hsmall : ell*η*h*D ≤ 1) (hf0 : f 0 = 0)
    (hder : ∀ y ∈ Icc 0 h, HasDerivWithinAt f (df y) (Icc 0 h) y)
    (hbound : ∀ y ∈ Icc 0 h, ‖df y‖ ≤ Creg*A*(ell*D+1/h))
    (hτ : τ ∈ Icc 0 (h*(1/2 : ℝ)^J)) :
    ‖f τ‖ ≤ 2*Creg*A*(1/2 : ℝ)^J/η := by
  have hpow : (1/2 : ℝ)^J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hτh : τ ∈ Icc 0 h := ⟨hτ.1,
    hτ.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hpow hh.le])⟩
  have hzero : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound (convex_Icc 0 h) hzero hτh
  rw [hf0, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ.1] at hb
  have hscalar : h*(ell*D+1/h) ≤ 2/η := by
    apply (le_div_iff₀ hη).2
    have heq : h*(ell*D+1/h)*η = ell*η*h*D+η := by
      field_simp
    rw [heq]
    linarith
  have hK : 0 ≤ Creg*A*(ell*D+1/h) := by positivity
  calc
    ‖f τ‖ ≤ Creg*A*(ell*D+1/h)*τ := hb
    _ ≤ Creg*A*(ell*D+1/h)*(h*(1/2 : ℝ)^J) :=
      mul_le_mul_of_nonneg_left hτ.2 hK
    _ = (Creg*A*(1/2 : ℝ)^J)*(h*(ell*D+1/h)) := by ring
    _ ≤ (Creg*A*(1/2 : ℝ)^J)*(2/η) :=
      mul_le_mul_of_nonneg_left hscalar (by positivity)
    _ = _ := by ring

omit [CompleteSpace E] in
/-- The source only assumes the first-derivative bound for positive times.
Smoothness of the actual flow gives continuity of its derivative at zero,
which supplies the omitted endpoint by closure. -/
theorem startup_consistency_positive_time (f df : ℝ → E) (J : ℕ)
    {h ell D η Creg A τ : ℝ} (hh : 0 < h) (hell : 0 ≤ ell) (hD : 0 ≤ D)
    (hη : 0 < η) (hη1 : η ≤ 1) (hCreg : 0 ≤ Creg) (hA : 0 ≤ A)
    (hsmall : ell*η*h*D ≤ 1) (hf0 : f 0 = 0)
    (hder : ∀ y ∈ Icc 0 h, HasDerivWithinAt f (df y) (Icc 0 h) y)
    (hdf : ContinuousOn df (Icc 0 h))
    (hbound : ∀ y ∈ Ioc 0 h, ‖df y‖ ≤ Creg*A*(ell*D+1/h))
    (hτ : τ ∈ Icc 0 (h*(1/2 : ℝ)^J)) :
    ‖f τ‖ ≤ 2*Creg*A*(1/2 : ℝ)^J/η := by
  have hclosed : closure (Ioc (0 : ℝ) h) = Icc 0 h := closure_Ioc hh.ne
  have hb : ∀ y ∈ Icc 0 h, ‖df y‖ ≤ Creg*A*(ell*D+1/h) := by
    intro y hy
    apply le_on_closure hbound
    · simpa only [hclosed] using hdf.norm
    · exact continuousOn_const
    · simpa only [hclosed] using hy
  exact startup_consistency f df J hh hell hD hη hη1 hCreg hA hsmall hf0 hder hb hτ

end SqrtDiffusion.CurrentUpper
