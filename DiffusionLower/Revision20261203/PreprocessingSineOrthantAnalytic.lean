import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact scalar Fourier calculation and literal single-frequency gate
geometry for the small-smoothing construction. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace DiffusionLower.Revision20261203
noncomputable section

private theorem integrable_gaussian_complex_phase (m : ℝ) (v : ℝ≥0) (a : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (Complex.I*(a*x))) (gaussianReal m v) := by
  apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
  filter_upwards [] with x
  rw [Complex.norm_exp]
  simp

theorem integral_gaussian_sine (m : ℝ) (v : ℝ≥0) (a : ℝ) :
    (∫ x, sin (a*x) ∂gaussianReal m v)=exp (-(v:ℝ)*a^2/2)*sin (a*m) := by
  let F := fun x : ℝ => Complex.exp (Complex.I*(a*x))
  have hF : Integrable F (gaussianReal m v) := integrable_gaussian_complex_phase m v a
  have h := charFun_gaussianReal (μ:=m) (v:=v) a
  change (∫ x, Complex.exp ((a*x:ℝ)*Complex.I) ∂gaussianReal m v) = _ at h
  have he : (∫ x, F x ∂gaussianReal m v) =
      Complex.exp ((-(v:ℝ)*a^2/2 : ℝ) + (a*m:ℝ)*Complex.I) := by
    refine (integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))).trans (h.trans ?_)
    · unfold F
      congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have hi := congrArg (fun z : ℂ => RCLike.im z) he
  change RCLike.im (∫ x, F x ∂gaussianReal m v) = _ at hi
  rw [← integral_im hF] at hi
  change (∫ x, Complex.im (F x) ∂gaussianReal m v) = Complex.im _ at hi
  rw [Complex.exp_add,Complex.exp_ofReal_mul_I,← Complex.ofReal_exp] at hi
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hi
  have hI (x : ℝ) : (F x).im=sin (a*x) := by
    unfold F
    rw [mul_comm,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
  simpa only [hI, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add] using hi

theorem integral_gaussian_cosine (m : ℝ) (v : ℝ≥0) (a : ℝ) :
    (∫ x, cos (a*x) ∂gaussianReal m v)=exp (-(v:ℝ)*a^2/2)*cos (a*m) := by
  let F := fun x : ℝ => Complex.exp (Complex.I*(a*x))
  have hF : Integrable F (gaussianReal m v) := integrable_gaussian_complex_phase m v a
  have h := charFun_gaussianReal (μ:=m) (v:=v) a
  change (∫ x, Complex.exp ((a*x:ℝ)*Complex.I) ∂gaussianReal m v) = _ at h
  have he : (∫ x, F x ∂gaussianReal m v) =
      Complex.exp ((-(v:ℝ)*a^2/2 : ℝ) + (a*m:ℝ)*Complex.I) := by
    refine (integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))).trans (h.trans ?_)
    · unfold F
      congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have hi := congrArg (fun z : ℂ => RCLike.re z) he
  change RCLike.re (∫ x, F x ∂gaussianReal m v) = _ at hi
  rw [← integral_re hF] at hi
  change (∫ x, Complex.re (F x) ∂gaussianReal m v) = Complex.re _ at hi
  rw [Complex.exp_add,Complex.exp_ofReal_mul_I,← Complex.ofReal_exp] at hi
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hi
  have hI (x : ℝ) : (F x).re=cos (a*x) := by
    unfold F
    rw [mul_comm,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_zero, zero_mul, sub_self, add_zero]
  simpa only [hI, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, mul_zero, zero_mul, sub_self, add_zero] using hi

theorem integral_gaussian_centered_sine_sq (v : ℝ≥0) (a : ℝ) :
    (∫ x, sin (a*x)^2 ∂gaussianReal 0 v)=(1-exp (-2*(v:ℝ)*a^2))/2 := by
  have hI : Integrable (fun x : ℝ => cos ((2*a)*x)) (gaussianReal 0 v) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
    exact Filter.Eventually.of_forall (fun x => abs_cos_le_one _)
  have he (x : ℝ) : sin (a*x)^2=(1-cos ((2*a)*x))/2 := by
    rw [show (2*a)*x=2*(a*x) by ring,cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (a*x)]
  simp_rw [he,div_eq_mul_inv]
  rw [integral_mul_const,integral_sub (integrable_const _) hI,integral_const,
    integral_gaussian_cosine]
  simp only [mul_zero,cos_zero,mul_one,probReal_univ,smul_eq_mul]
  rw [show -(v:ℝ)*(2*a)^2/2=-2*(v:ℝ)*a^2 by ring]

/-- The frequency bands are genuinely disjoint, even with arbitrary query
time and a nonhomogeneous realization of the signs. -/
theorem geometric_frequency_window_unique {B M lo hi s : ℝ}
    (hB : 1 < B) (hM : 0 < M) (hlo : 0 < lo) (hSep : hi < B*lo)
    {i j : ℕ} (hi1 : lo ≤ s*(M*B^i)) (hi2 : s*(M*B^i) ≤ hi)
    (hj1 : lo ≤ s*(M*B^j)) (hj2 : s*(M*B^j) ≤ hi) :
    i=j := by
  have hOrdered : ∀ x y : ℕ, x<y → lo ≤ s*(M*B^x) → s*(M*B^y) ≤ hi → False := by
    intro x y hxy hLow hHigh
    have hS : 0 ≤ s := by
      by_contra! hn
      exact (not_lt_of_ge (hlo.trans_le hLow).le) (mul_neg_of_neg_of_pos hn (by positivity))
    have hPow : B^(x+1) ≤ B^y := pow_le_pow_right₀ hB.le (by omega)
    have hNext : B*lo ≤ s*(M*B^y) := by
      calc
        _ ≤ B*(s*(M*B^x)) := mul_le_mul_of_nonneg_left hLow (by positivity)
        _ = s*(M*B^(x+1)) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hM.le) hS
    exact (not_lt_of_ge (hNext.trans hHigh)) hSep
  rcases lt_trichotomy i j with h|h|h
  · exact (hOrdered _ _ h hi1 hj2).elim
  · exact h
  · exact (hOrdered _ _ h hj1 hi2).elim

end
end DiffusionLower.Revision20261203
