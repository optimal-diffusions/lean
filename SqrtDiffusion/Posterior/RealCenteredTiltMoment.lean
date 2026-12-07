import SqrtDiffusion.Posterior.TiltedHullControl.TiltIntegrals

/-! # A centered real Euler tilt has a quadratic raw exponential-moment cost

The source common exponential moment controls the centered statistic directly.
The estimate does not replace the residual inner product by a dimension-sized norm.
-/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior

/-- Global real second-order exponential remainder, from the proved complex series bound. -/
theorem exp_sub_one_sub_le_sq_mul_exp_abs (x : ℝ) :
    Real.exp x-1-x ≤ x^2*Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 2
  have hs : ∑ m ∈ Finset.range 2, (x:ℂ)^m/(m.factorial:ℂ) = 1+(x:ℂ) := by
    norm_num [Finset.sum_range_succ]
  rw [hs, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h
  calc
    _ = Real.exp x-(1+x) := by ring
    _ ≤ |Real.exp x-(1+x)| := le_abs_self _
    _ ≤ _ := h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {A Θ : Ω → ℝ} {θ D η : ℝ}

/-- Centering removes the linear exponential cost; all integrability is retained. -/
theorem integral_exp_centered_le_of_exponential_moment
    (hAm : Measurable A) (hA : Integrable A μ) (hcenter : (∫ x, A x ∂μ)=0)
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0≤Θ x) (hdom : ∀ x, |A x| ≤Θ x)
    (hθ : 0<θ) (hD : 1≤D) (hη : 8*|η| *D≤θ)
    (hexp : Integrable (fun x => Real.exp (θ*Θ x)) μ)
    (hbound : (∫ x, Real.exp (θ*Θ x) ∂μ)≤Real.exp D) :
    Integrable (fun x => Real.exp (η*A x)) μ ∧
      (∫ x, Real.exp (η*A x) ∂μ) ≤ 1+112*(|η| *D/θ)^2 := by
  have hηθ : |η| ≤θ := by nlinarith [abs_nonneg η]
  have habs (x : Ω) : |η*A x| ≤|η| *Θ x := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hdom x) (abs_nonneg _)
  have he : Integrable (fun x => Real.exp (η*A x)) μ :=
    hexp.mono' ((hAm.const_mul η).exp).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans ((habs x).trans
        (mul_le_mul_of_nonneg_right hηθ (hΘ x))))
  obtain ⟨hm,hmBound⟩ := integral_sq_mul_exp_le_of_exponential_moment hΘm hΘ hθ hD
    (abs_nonneg η) hη hexp hbound
  have hp (x : Ω) : Real.exp (η*A x)-1-η*A x ≤
      η^2*(Θ x^2*Real.exp (2*|η| *Θ x)) := by
    refine (exp_sub_one_sub_le_sq_mul_exp_abs _).trans ?_
    have hs : (η*A x)^2≤η^2*Θ x^2 := by
      rw [mul_pow]
      have ha : (A x)^2≤(Θ x)^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (A x)) (hΘ x)).2 (hdom x)
      exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    have hE : Real.exp |η*A x| ≤ Real.exp (2*|η| *Θ x) := by
      apply Real.exp_le_exp.mpr
      nlinarith [habs x,mul_nonneg (abs_nonneg η) (hΘ x)]
    calc
      _ ≤ (η^2*Θ x^2)*Real.exp (2*|η| *Θ x) :=
        mul_le_mul hs hE (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  have hi := integral_mono ((he.sub (integrable_const (1:ℝ))).sub (hA.const_mul η))
    (hm.const_mul (η^2)) hp
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (f := fun x => Real.exp (η*A x)-1)
      (he.sub (integrable_const _)) (hA.const_mul η),
    integral_sub he (integrable_const _), integral_const_mul,integral_const_mul,hcenter] at hi
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,mul_zero,sub_zero] at hi
  have hb := mul_le_mul_of_nonneg_left hmBound (sq_nonneg η)
  have heq : η^2*(112*D^2/θ^2) = 112*(|η| *D/θ)^2 := by
    rw [div_pow,mul_pow,sq_abs]
    ring
  rw [heq] at hb
  exact ⟨he,by linarith⟩

end SqrtDiffusion.Posterior
