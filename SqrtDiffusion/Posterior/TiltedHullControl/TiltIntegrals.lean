import SqrtDiffusion.Posterior.ExponentialMoments
import SqrtDiffusion.Posterior.EulerTiltExponent

/-!
# Integrals of an exponential tilt against a measure with an exponential moment

Let `ν` be a probability measure and `Θ ≥ 0` a measurable statistic with an
integrable exponential moment `∫ exp(θ Θ) dν ≤ exp D`.  A complex tilt `g` with
`‖g‖ ≤ b Θ` and `8 b D ≤ θ` satisfies explicit first and second moment bounds
for `exp g - 1` and a tail bound for `Θ exp(b Θ)`.  No bound is assumed that
contains the conclusion; only the exponential moment.
-/

noncomputable section

open MeasureTheory

namespace SqrtDiffusion.Posterior

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {Θ : Ω → ℝ}

/-- A smaller exponential coefficient is integrable when a larger one is. -/
theorem integrable_exp_mul_of_le (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) {a a' : ℝ}
    (haa : a ≤ a') (h : Integrable (fun x => Real.exp (a' * Θ x)) ν) :
    Integrable (fun x => Real.exp (a * Θ x)) ν := by
  refine h.mono' ((measurable_const.mul hΘm).exp).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haa (hΘ x))

/-- The exponential moment is monotone in the coefficient. -/
theorem integral_exp_mul_le_of_le (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) {a a' : ℝ}
    (haa : a ≤ a') (h : Integrable (fun x => Real.exp (a' * Θ x)) ν) :
    (∫ x, Real.exp (a * Θ x) ∂ν) ≤ ∫ x, Real.exp (a' * Θ x) ∂ν :=
  integral_mono (integrable_exp_mul_of_le hΘm hΘ haa h) h fun x =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haa (hΘ x))

private theorem exp_le_three {y : ℝ} (hy : y ≤ 1) : Real.exp y ≤ 3 :=
  (Real.exp_le_exp.mpr hy).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

section Moments

variable [IsProbabilityMeasure ν]

/-- First weighted moment: `∫ Θ exp(bΘ) dν ≤ 16 D/θ` for `8bD ≤ θ`. -/
theorem integral_mul_exp_le_of_exponential_moment (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {θ D b : ℝ} (hθ : 0 < θ) (hD : 1 ≤ D) (hb0 : 0 ≤ b) (hb : 8 * b * D ≤ θ)
    (hexp : Integrable (fun x => Real.exp (θ * Θ x)) ν)
    (hK : (∫ x, Real.exp (θ * Θ x) ∂ν) ≤ Real.exp D) :
    Integrable (fun x => Θ x * Real.exp (b * Θ x)) ν ∧
      (∫ x, Θ x * Real.exp (b * Θ x) ∂ν) ≤ 16 * D / θ := by
  have hbθ : b ≤ θ / 8 := by nlinarith
  have hint : Integrable (fun x => Real.exp ((b + 2 * (θ / 4)) * Θ x)) ν :=
    integrable_exp_mul_of_le hΘm hΘ (by linarith) hexp
  have hmom : (∫ x, Real.exp ((b + 2 * (θ / 4)) * Θ x) ∂ν) ≤ Real.exp D :=
    (integral_exp_mul_le_of_le hΘm hΘ (by linarith) hexp).trans hK
  have hint1 : Integrable (fun x => Θ x * Real.exp (b * Θ x)) ν := by
    have h := integrable_rpow_mul_exp_of_exponential hΘm hΘ (p := 1) (a := θ / 4) (b := b)
      (by norm_num) (by positivity) (integrable_exp_mul_of_le hΘm hΘ (by linarith) hexp)
    simpa only [Real.rpow_one] using h
  refine ⟨hint1, ?_⟩
  have hsplit := integral_rpow_mul_exp_le_split hΘm hΘ (p := 1) (a := θ / 4) (b := b)
    (R := 4 * D / θ) (K := D) (by norm_num) (by positivity) hb0 (by positivity) hint hmom
  simp only [Real.rpow_one] at hsplit
  have hR : θ / 4 * (4 * D / θ) = D := by field_simp
  have hbR : b * (4 * D / θ) ≤ 1 := by
    have : b * (4 * D / θ) = 4 * b * D / θ := by ring
    rw [this, div_le_iff₀ hθ]
    nlinarith
  have hmf : momentFactor 1 (θ / 4) = 4 / θ := by
    simp only [momentFactor, Real.rpow_one]
    field_simp
  rw [hmf, show D - θ / 4 * (4 * D / θ) = 0 by rw [hR]; ring, Real.exp_zero, mul_one] at hsplit
  refine hsplit.trans ?_
  have h3 := exp_le_three hbR
  have hRnn : 0 ≤ 4 * D / θ := by positivity
  calc
    4 * D / θ * Real.exp (b * (4 * D / θ)) + 4 / θ ≤ 4 * D / θ * 3 + 4 / θ :=
      add_le_add_left (mul_le_mul_of_nonneg_left h3 hRnn) _
    _ ≤ 16 * D / θ := by
      have : 4 / θ ≤ 4 * D / θ := div_le_div_of_nonneg_right (by nlinarith) hθ.le
      have e : 4 * D / θ * 3 + 4 * D / θ = 16 * D / θ := by ring
      linarith

/-- Second weighted moment: `∫ Θ² exp(2bΘ) dν ≤ 112 D²/θ²` for `8bD ≤ θ`. -/
theorem integral_sq_mul_exp_le_of_exponential_moment (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {θ D b : ℝ} (hθ : 0 < θ) (hD : 1 ≤ D) (hb0 : 0 ≤ b) (hb : 8 * b * D ≤ θ)
    (hexp : Integrable (fun x => Real.exp (θ * Θ x)) ν)
    (hK : (∫ x, Real.exp (θ * Θ x) ∂ν) ≤ Real.exp D) :
    Integrable (fun x => Θ x ^ 2 * Real.exp (2 * b * Θ x)) ν ∧
      (∫ x, Θ x ^ 2 * Real.exp (2 * b * Θ x) ∂ν) ≤ 112 * D ^ 2 / θ ^ 2 := by
  have hbθ : b ≤ θ / 8 := by nlinarith
  have hint : Integrable (fun x => Real.exp ((2 * b + 2 * (θ / 4)) * Θ x)) ν :=
    integrable_exp_mul_of_le hΘm hΘ (by linarith) hexp
  have hmom : (∫ x, Real.exp ((2 * b + 2 * (θ / 4)) * Θ x) ∂ν) ≤ Real.exp D :=
    (integral_exp_mul_le_of_le hΘm hΘ (by linarith) hexp).trans hK
  have hint1 : Integrable (fun x => Θ x ^ 2 * Real.exp (2 * b * Θ x)) ν := by
    have h := integrable_rpow_mul_exp_of_exponential hΘm hΘ (p := 2) (a := θ / 4) (b := 2 * b)
      (by norm_num) (by positivity) (integrable_exp_mul_of_le hΘm hΘ (by linarith) hexp)
    simpa only [Real.rpow_two] using h
  refine ⟨hint1, ?_⟩
  have hsplit := integral_rpow_mul_exp_le_split hΘm hΘ (p := 2) (a := θ / 4) (b := 2 * b)
    (R := 4 * D / θ) (K := D) (by norm_num) (by positivity) (by positivity) (by positivity)
    hint hmom
  simp only [Real.rpow_two] at hsplit
  have hR : θ / 4 * (4 * D / θ) = D := by field_simp
  have hbR : 2 * b * (4 * D / θ) ≤ 1 := by
    have : 2 * b * (4 * D / θ) = 8 * b * D / θ := by ring
    rw [this, div_le_iff₀ hθ]
    nlinarith
  have hmf : momentFactor 2 (θ / 4) = 64 / θ ^ 2 := by
    simp only [momentFactor]
    rw [show (2 : ℝ) / (θ / 4) = 8 / θ by field_simp; norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
    norm_num
  rw [hmf, show D - θ / 4 * (4 * D / θ) = 0 by rw [hR]; ring, Real.exp_zero, mul_one] at hsplit
  refine hsplit.trans ?_
  have h3 := exp_le_three hbR
  have hRnn : 0 ≤ (4 * D / θ) ^ 2 := by positivity
  have hθ2 : 0 < θ ^ 2 := by positivity
  calc
    (4 * D / θ) ^ 2 * Real.exp (2 * b * (4 * D / θ)) + 64 / θ ^ 2 ≤
        (4 * D / θ) ^ 2 * 3 + 64 / θ ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left h3 hRnn) _
    _ ≤ 112 * D ^ 2 / θ ^ 2 := by
      have e1 : (4 * D / θ) ^ 2 * 3 = 48 * D ^ 2 / θ ^ 2 := by field_simp; norm_num
      have e2 : 64 / θ ^ 2 ≤ 64 * D ^ 2 / θ ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith) hθ2.le
      have e3 : 48 * D ^ 2 / θ ^ 2 + 64 * D ^ 2 / θ ^ 2 = 112 * D ^ 2 / θ ^ 2 := by ring
      linarith

omit [IsProbabilityMeasure ν] in
/-- Tail bound: `∫ Θ exp(bΘ) 1_{Θ ≥ R} dν ≤ (4/θ) exp(D - θR/4)`, for `b ≤ θ/2`. -/
theorem integral_weightedExpTail_le_of_exponential_moment (hΘm : Measurable Θ)
    (hΘ : ∀ x, 0 ≤ Θ x) {θ D b : ℝ} (R : ℝ) (hθ : 0 < θ) (hbθ : b ≤ θ / 2)
    (hexp : Integrable (fun x => Real.exp (θ * Θ x)) ν)
    (hK : (∫ x, Real.exp (θ * Θ x) ∂ν) ≤ Real.exp D) :
    Integrable (fun x => weightedExpTail Θ 1 b R x) ν ∧
      (∫ x, weightedExpTail Θ 1 b R x ∂ν) ≤ 4 / θ * Real.exp (D - θ / 4 * R) := by
  have hint : Integrable (fun x => Real.exp ((b + 2 * (θ / 4)) * Θ x)) ν :=
    integrable_exp_mul_of_le hΘm hΘ (by linarith) hexp
  have hmom : (∫ x, Real.exp ((b + 2 * (θ / 4)) * Θ x) ∂ν) ≤ Real.exp D :=
    (integral_exp_mul_le_of_le hΘm hΘ (by linarith) hexp).trans hK
  refine ⟨integrable_weightedExpTail hΘm hΘ (p := 1) (a := θ / 4) (b := b) (R := R)
    (by norm_num) (by positivity) hint, ?_⟩
  have h := integral_weightedExpTail_le_of_moment_bound hΘm hΘ (p := 1) (a := θ / 4) (b := b)
    (R := R) (K := D) (by norm_num) (by positivity) hint hmom
  have hmf : momentFactor 1 (θ / 4) = 4 / θ := by
    simp only [momentFactor, Real.rpow_one]
    field_simp
  rwa [hmf] at h

end Moments

section Tilt

variable {g : Ω → ℂ}

/-- Pointwise: `‖exp g‖ ≤ exp ‖g‖`. -/
theorem norm_cexp_le_exp_norm (z : ℂ) : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (Complex.re_le_norm z)

/-- Pointwise tilt bound from `‖g‖ ≤ bΘ`. -/
theorem norm_cexp_sub_one_le_of_norm_le {z : ℂ} {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hz : ‖z‖ ≤ b * y) : ‖Complex.exp z - 1‖ ≤ (b * y) * Real.exp (b * y) :=
  (norm_cexp_sub_one_le_mul_exp z).trans
    (mul_le_mul hz (Real.exp_le_exp.mpr hz) (Real.exp_nonneg _) (mul_nonneg hb hy))

/-- `∫ ‖exp g - 1‖ dν ≤ 16 b D/θ`. -/
theorem integral_norm_cexp_sub_one_le_of_exponential_moment [IsProbabilityMeasure ν]
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hgm : Measurable g) {b : ℝ} (hb0 : 0 ≤ b)
    (hg : ∀ x, ‖g x‖ ≤ b * Θ x) {θ D : ℝ} (hθ : 0 < θ) (hD : 1 ≤ D) (hb : 8 * b * D ≤ θ)
    (hexp : Integrable (fun x => Real.exp (θ * Θ x)) ν)
    (hK : (∫ x, Real.exp (θ * Θ x) ∂ν) ≤ Real.exp D) :
    Integrable (fun x => ‖Complex.exp (g x) - 1‖) ν ∧
      (∫ x, ‖Complex.exp (g x) - 1‖ ∂ν) ≤ 16 * (b * D / θ) := by
  obtain ⟨hi, hI⟩ := integral_mul_exp_le_of_exponential_moment hΘm hΘ hθ hD hb0 hb hexp hK
  have hpt (x : Ω) : ‖Complex.exp (g x) - 1‖ ≤ b * (Θ x * Real.exp (b * Θ x)) := by
    have h := norm_cexp_sub_one_le_of_norm_le hb0 (hΘ x) (hg x)
    linarith [h, show (b * Θ x) * Real.exp (b * Θ x) = b * (Θ x * Real.exp (b * Θ x)) by ring]
  have hmaj := hi.const_mul b
  have hint : Integrable (fun x => ‖Complex.exp (g x) - 1‖) ν := by
    refine hmaj.mono' ((hgm.cexp.sub measurable_const).norm.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hpt x
  refine ⟨hint, ?_⟩
  calc
    (∫ x, ‖Complex.exp (g x) - 1‖ ∂ν) ≤ ∫ x, b * (Θ x * Real.exp (b * Θ x)) ∂ν :=
      integral_mono hint hmaj hpt
    _ = b * ∫ x, Θ x * Real.exp (b * Θ x) ∂ν := integral_const_mul _ _
    _ ≤ b * (16 * D / θ) := mul_le_mul_of_nonneg_left hI hb0
    _ = 16 * (b * D / θ) := by ring

/-- `∫ ‖exp g - 1‖² dν ≤ 112 (b D/θ)²`. -/
theorem integral_sq_norm_cexp_sub_one_le_of_exponential_moment_sq [IsProbabilityMeasure ν]
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hgm : Measurable g) {b : ℝ} (hb0 : 0 ≤ b)
    (hg : ∀ x, ‖g x‖ ≤ b * Θ x) {θ D : ℝ} (hθ : 0 < θ) (hD : 1 ≤ D) (hb : 8 * b * D ≤ θ)
    (hexp : Integrable (fun x => Real.exp (θ * Θ x)) ν)
    (hK : (∫ x, Real.exp (θ * Θ x) ∂ν) ≤ Real.exp D) :
    Integrable (fun x => ‖Complex.exp (g x) - 1‖ ^ 2) ν ∧
      (∫ x, ‖Complex.exp (g x) - 1‖ ^ 2 ∂ν) ≤ 112 * (b * D / θ) ^ 2 := by
  obtain ⟨hi, hI⟩ := integral_sq_mul_exp_le_of_exponential_moment hΘm hΘ hθ hD hb0 hb hexp hK
  have hpt (x : Ω) : ‖Complex.exp (g x) - 1‖ ^ 2 ≤ b ^ 2 * (Θ x ^ 2 * Real.exp (2 * b * Θ x)) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_cexp_sub_one_le_of_norm_le hb0 (hΘ x) (hg x)) 2
    have e : ((b * Θ x) * Real.exp (b * Θ x)) ^ 2 =
        b ^ 2 * (Θ x ^ 2 * Real.exp (2 * b * Θ x)) := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    linarith
  have hmaj := hi.const_mul (b ^ 2)
  have hint : Integrable (fun x => ‖Complex.exp (g x) - 1‖ ^ 2) ν := by
    refine hmaj.mono' (((hgm.cexp.sub measurable_const).norm.pow_const 2).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt x
  refine ⟨hint, ?_⟩
  calc
    (∫ x, ‖Complex.exp (g x) - 1‖ ^ 2 ∂ν) ≤ ∫ x, b ^ 2 * (Θ x ^ 2 * Real.exp (2 * b * Θ x)) ∂ν :=
      integral_mono hint hmaj hpt
    _ = b ^ 2 * ∫ x, Θ x ^ 2 * Real.exp (2 * b * Θ x) ∂ν := integral_const_mul _ _
    _ ≤ b ^ 2 * (112 * D ^ 2 / θ ^ 2) := mul_le_mul_of_nonneg_left hI (sq_nonneg b)
    _ = 112 * (b * D / θ) ^ 2 := by ring

end Tilt

end SqrtDiffusion.Posterior
