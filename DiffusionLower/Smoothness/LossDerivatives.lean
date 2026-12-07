import DiffusionLower.Smoothness.TemperedKernel
import DiffusionLower.Smoothness.TemperedCutoff

/-!
# Derivative bounds for the loss integrand

Milestone M7.6e.  `Dense.loss` integrates `lossIntegrand` over all of `ℝ^m`, so
`IsDominatedDerivFamily` asks for a dominating function at every order of
differentiation in the noise variance.  Writing

  `lossIntegrand = ‖Ñ‖² / (referenceDensity · likelihoodRatio)`,
  `Ñ = ∑ (gaussianKernel / cloudSize) · (1 - cutoff (likelihoodWeight / K)) • posteriorResidual`,

keeps the cancellation that term-wise differentiation destroys: `Ñ` inherits
the Gaussian decay of the kernels, the suppression factors and the posterior
residuals are bounded with all their derivatives, and the single remaining
reciprocal density is handled by `Tempered.inv`.  Every order is then dominated
by a fixed Gaussian, uniformly over a compact range of noise variances, and
`loss` is `C^∞`.

The Gaussian envelope of `Smoothness/Loss.lean` is proved here, since that file
depends on this one.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators

namespace DiffusionLower.Dense

variable {m : ℕ}

/-! ### Gaussian envelopes -/

/-- `|x - y|² ≥ |x|²/2 - |y|²`, the elementary splitting behind every
Gaussian domination below. -/
theorem half_normSq_sub_le (x y : Euc m) : ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  have hxy : ‖x - y‖ ^ 2 ≥ (‖x‖ - ‖y‖) ^ 2 ∨ ‖x‖ ≤ ‖y‖ := by
    by_cases h : ‖y‖ ≤ ‖x‖
    · left
      have hnn : 0 ≤ ‖x‖ - ‖y‖ := by linarith
      nlinarith [norm_nonneg (x - y)]
    · exact Or.inr (le_of_not_ge h)
  rcases hxy with h | h
  · nlinarith [sq_nonneg (‖x‖ - 2 * ‖y‖)]
  · nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]

/-- A Gaussian envelope for the Gaussian kernel, uniform over `t ∈ (0, t₂]`
with `t₁ ≤ t`. -/
theorem gaussianKernel_le_envelope {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂)
    {t : ℝ} (htl : t₁ ≤ t) (htr : t ≤ t₂) (x y : Euc m) :
    gaussianKernel m t (x - y) ≤
      (2 * Real.pi * t₁) ^ (-(m : ℝ) / 2) * Real.exp (‖y‖ ^ 2 / (2 * t₂)) *
        Real.exp (-‖x‖ ^ 2 / (4 * t₂)) := by
  have ht : 0 < t := lt_of_lt_of_le ht₁ htl
  have ht2 : 0 < t₂ := lt_of_lt_of_le ht₁ ht₂
  have hpow : (2 * Real.pi * t) ^ (-(m : ℝ) / 2) ≤ (2 * Real.pi * t₁) ^ (-(m : ℝ) / 2) := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) ?_
    simp only [neg_div]
    exact neg_nonpos.2 (by positivity)
  have hexp : Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ≤
      Real.exp (‖y‖ ^ 2 / (2 * t₂)) * Real.exp (-‖x‖ ^ 2 / (4 * t₂)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have ha : (0 : ℝ) ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    have hkey := half_normSq_sub_le x y
    have e1 : -‖x - y‖ ^ 2 / (2 * t) ≤ -‖x - y‖ ^ 2 / (2 * t₂) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [ha, htr]
    have e2 : -‖x - y‖ ^ 2 / (2 * t₂) ≤ ‖y‖ ^ 2 / (2 * t₂) + -‖x‖ ^ 2 / (4 * t₂) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hkey, ht2, mul_pos ht2 ht2]
    exact e1.trans e2
  calc gaussianKernel m t (x - y)
      = (2 * Real.pi * t) ^ (-(m : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t)) := rfl
    _ ≤ (2 * Real.pi * t₁) ^ (-(m : ℝ) / 2) *
        (Real.exp (‖y‖ ^ 2 / (2 * t₂)) * Real.exp (-‖x‖ ^ 2 / (4 * t₂))) := by
        refine mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- The Gaussian envelope is integrable. -/
theorem integrable_envelope {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Euc m => Real.exp (-‖x‖ ^ 2 / (2 * s))) volume := by
  have hbase : (0 : ℝ) < 2 * Real.pi * s := by positivity
  have h := (PhysicalChannel.integrable_smoothedDensity (Measure.dirac (0 : Euc m)) hs).const_mul
    ((2 * Real.pi * s) ^ ((m : ℝ) / 2))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show (2 * Real.pi * s) ^ ((m : ℝ) / 2) * smoothedDensity (Measure.dirac (0 : Euc m)) s x
    = Real.exp (-‖x‖ ^ 2 / (2 * s))
  rw [smoothedDensity_dirac, sub_zero, gaussianKernel, ← mul_assoc,
    ← Real.rpow_add hbase,
    show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- The integrable Gaussian envelope, in the form the bounds use. -/
theorem integrable_envelope' {t₂ : ℝ} (ht₂ : 0 < t₂) :
    Integrable (fun x : Euc m => Real.exp (-‖x‖ ^ 2 / (4 * t₂))) volume := by
  have h := integrable_envelope (m := m) (s := 2 * t₂) (by positivity)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show Real.exp (-‖x‖ ^ 2 / (2 * (2 * t₂))) = Real.exp (-‖x‖ ^ 2 / (4 * t₂))
  ring_nf

/-- An exponential factor is absorbed by a slightly weaker Gaussian. -/
theorem exp_mul_envelope_le {b t₂ : ℝ} (ht₂ : 0 < t₂) (x : Euc m) :
    Real.exp (b * ‖x‖) * Real.exp (-‖x‖ ^ 2 / (4 * t₂)) ≤
      Real.exp (2 * b ^ 2 * t₂) * Real.exp (-‖x‖ ^ 2 / (8 * t₂)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hx : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hkey : b * ‖x‖ - ‖x‖ ^ 2 / (8 * t₂) ≤ 2 * b ^ 2 * t₂ := by
    have h8 : (0 : ℝ) < 8 * t₂ := by positivity
    have hmul : (b * ‖x‖ - 2 * b ^ 2 * t₂) * (8 * t₂) ≤ ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - 4 * b * t₂)]
    have h' := (le_div_iff₀ h8).2 hmul
    linarith
  have h1 : -‖x‖ ^ 2 / (4 * t₂) = -‖x‖ ^ 2 / (8 * t₂) + -‖x‖ ^ 2 / (8 * t₂) := by
    field_simp
    ring
  rw [h1]
  have h2 : ‖x‖ ^ 2 / (8 * t₂) = -(-‖x‖ ^ 2 / (8 * t₂)) := by ring
  linarith [hkey, h2]

/-- The integrable Gaussian envelope, in the form the derivative bounds use. -/
theorem integrable_envelope8 {t₂ : ℝ} (ht₂ : 0 < t₂) :
    Integrable (fun x : Euc m => Real.exp (-‖x‖ ^ 2 / (8 * t₂))) volume := by
  have h := integrable_envelope (m := m) (s := 4 * t₂) (by positivity)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show Real.exp (-‖x‖ ^ 2 / (2 * (4 * t₂))) = Real.exp (-‖x‖ ^ 2 / (8 * t₂))
  ring_nf

/-! ### Comparing the kernel with the reference density -/

/-- Two kernels displaced by points of the public ball are comparable, with a
loss exponential in `‖x‖` and uniform over a compact range of variances. -/
theorem gaussianKernel_le_mul_gaussianKernel {t₁ : ℝ} (ht₁ : 0 < t₁) {t : ℝ} (ht : t₁ ≤ t)
    {x c y : Euc m} (hc : ‖c‖ ≤ 3 * Real.sqrt m) (hy : ‖y‖ ≤ 3 * Real.sqrt m) :
    gaussianKernel m t (x - c) ≤
      Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) * gaussianKernel m t (x - y) := by
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht
  have hsm : (0 : ℝ) ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hsq : (3 * Real.sqrt m) ^ 2 = 9 * m := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  have hq : (0 : ℝ) ≤ 12 * Real.sqrt m * ‖x‖ + 36 * m := by positivity
  have key : ‖x - y‖ ^ 2 - ‖x - c‖ ^ 2 ≤ 12 * Real.sqrt m * ‖x‖ + 36 * m := by
    have h1 : ‖x - y‖ ≤ ‖x‖ + 3 * Real.sqrt m := le_trans (norm_sub_le x y) (by linarith)
    have h2 : ‖x‖ - 3 * Real.sqrt m ≤ ‖x - c‖ := by
      have := norm_sub_norm_le x c
      linarith
    have h3 : ‖x‖ ^ 2 - 2 * (3 * Real.sqrt m) * ‖x‖ ≤ ‖x - c‖ ^ 2 := by
      rcases le_or_gt (3 * Real.sqrt m) ‖x‖ with hcase | hcase
      · nlinarith [norm_nonneg (x - c)]
      · nlinarith [norm_nonneg (x - c), norm_nonneg x]
    have h4 : ‖x - y‖ ^ 2 ≤ (‖x‖ + 3 * Real.sqrt m) ^ 2 := by
      nlinarith [norm_nonneg (x - y), norm_nonneg x]
    nlinarith [h3, h4, hsq, Nat.cast_nonneg (α := ℝ) m]
  have hexp : Real.exp (-‖x - c‖ ^ 2 / (2 * t)) ≤
      Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hdiv : (‖x - y‖ ^ 2 - ‖x - c‖ ^ 2) / (2 * t)
        ≤ (12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [key, hq, ht₁, ht]
    have hsplit : -‖x - c‖ ^ 2 / (2 * t) - -‖x - y‖ ^ 2 / (2 * t)
        = (‖x - y‖ ^ 2 - ‖x - c‖ ^ 2) / (2 * t) := by ring
    linarith
  calc gaussianKernel m t (x - c)
      = (2 * Real.pi * t) ^ (-(m : ℝ) / 2) * Real.exp (-‖x - c‖ ^ 2 / (2 * t)) := rfl
    _ ≤ (2 * Real.pi * t) ^ (-(m : ℝ) / 2) *
        (Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) *
          Real.exp (-‖x - y‖ ^ 2 / (2 * t))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) * gaussianKernel m t (x - y) := by
        rw [gaussianKernel]; ring

/-- **The kernel at a codebook point is dominated by the reference density**,
with a loss exponential in `‖x‖`. -/
theorem gaussianKernel_le_mul_referenceDensity (hm : 1 ≤ m) {t₁ : ℝ} (ht₁ : 0 < t₁) {t : ℝ}
    (ht : t₁ ≤ t) {x c : Euc m} (hc : ‖c‖ ≤ 3 * Real.sqrt m) :
    gaussianKernel m t (x - c) ≤
      Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) * referenceDensity m t x := by
  have hprob := Cloud.isProbabilityMeasure_reference hm
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht
  have hint : Integrable (fun y => gaussianKernel m t (x - y)) (Cloud.reference m) :=
    PhysicalChannel.integrable_gaussianKernel _ ht0 x
  calc gaussianKernel m t (x - c)
      = ∫ _y, gaussianKernel m t (x - c) ∂(Cloud.reference m) := by simp
    _ ≤ ∫ y, Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) *
          gaussianKernel m t (x - y) ∂(Cloud.reference m) := by
        refine integral_mono_ae (integrable_const _) (hint.const_mul _) ?_
        filter_upwards [ae_norm_reference_le m] with y hy
        exact gaussianKernel_le_mul_gaussianKernel ht₁ ht hc hy
    _ = Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) * referenceDensity m t x := by
        rw [integral_const_mul]
        rfl

/-! ### The pieces of the loss integrand -/

/-- The logarithmic `t`-derivative of a codebook kernel. -/
noncomputable def kernelLogDeriv (m : ℕ) (c : Euc m) (t : ℝ) (x : Euc m) : ℝ :=
  deriv (fun s => gaussianKernel m s (x - c)) t * (gaussianKernel m t (x - c))⁻¹

/-- The logarithmic `t`-derivative of the reference density. -/
noncomputable def densityLogDeriv (m : ℕ) (t : ℝ) (x : Euc m) : ℝ :=
  deriv (fun s => referenceDensity m s x) t * (referenceDensity m t x)⁻¹

theorem tempered_kernelLogDeriv (m : ℕ) (c : Euc m) :
    Tempered (fun _ (_ : Euc m) => (1 : ℝ)) (kernelLogDeriv m c) := by
  have h1 := (tempered_kernel_shift m c).deriv
  have h2 := Tempered.inv (fun t ht x => gaussianKernel_pos ht (x - c))
    (tempered_kernel_shift m c)
  refine (h1.mul h2).mono fun t ht x => ?_
  rw [mul_inv_cancel₀ (gaussianKernel_pos ht (x - c)).ne']

theorem tempered_densityLogDeriv (hm : 1 ≤ m) :
    Tempered (fun _ (_ : Euc m) => (1 : ℝ)) (densityLogDeriv m) := by
  have h1 := (tempered_referenceDensity hm).deriv
  have h2 := tempered_inv_referenceDensity hm
  refine (h1.mul h2).mono fun t ht x => ?_
  rw [mul_inv_cancel₀ (referenceDensity_pos hm ht x).ne']

/-- The likelihood weight, bounded by the ratio of the kernel to the density. -/
theorem tempered_likelihoodWeight (hm : 1 ≤ m) (C : Book m) (ij : WordIndex m) :
    Tempered (fun t (x : Euc m) => gaussianKernel m t (x - (C ij : Euc m)) *
        (referenceDensity m t x)⁻¹)
      (fun t x => likelihoodWeight C t x ij) := by
  have hn : ((cloudSize m ij.1 : ℝ)) ≠ 0 := by exact_mod_cast (cloudSize_pos m ij.1).ne'
  have hprod := (tempered_kernel_shift m (C ij : Euc m)).mul (tempered_inv_referenceDensity hm)
  have hscal := (Tempered.const ((cloudSize m ij.1 : ℝ)⁻¹)).mul hprod
  refine (hscal.congr fun t ht x => ?_).congr_weight fun t x => by ring
  rw [likelihoodWeight, div_eq_mul_inv, mul_inv]
  ring

/-- The likelihood weight is bounded, with all its derivatives. -/
theorem tempered_likelihoodWeight_one (hm : 1 ≤ m) (C : Book m) (ij : WordIndex m) :
    Tempered (fun _ (_ : Euc m) => (1 : ℝ)) (fun t x => likelihoodWeight C t x ij) := by
  refine (tempered_likelihoodWeight hm C ij).mono_exp (fun _ _ _ => zero_le_one) ?_
  intro t₁ t₂ ht₁
  refine ⟨Real.exp (36 * m / (2 * t₁)), 12 * Real.sqrt m / (2 * t₁), (Real.exp_pos _).le,
    by positivity, fun t ht x => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht.1
  have hD := referenceDensity_pos hm ht0 x
  have hbd := gaussianKernel_le_mul_referenceDensity hm ht₁ ht.1 (x := x)
    (c := (C ij : Euc m)) (norm_word (C ij))
  have hsplit : Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁))
      = Real.exp (36 * m / (2 * t₁)) * Real.exp (12 * Real.sqrt m / (2 * t₁) * ‖x‖) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hsplit] at hbd
  have hfinal : gaussianKernel m t (x - (C ij : Euc m)) * (referenceDensity m t x)⁻¹
      ≤ Real.exp (36 * m / (2 * t₁)) * Real.exp (12 * Real.sqrt m / (2 * t₁) * ‖x‖) := by
    calc gaussianKernel m t (x - (C ij : Euc m)) * (referenceDensity m t x)⁻¹
        ≤ (Real.exp (36 * m / (2 * t₁)) * Real.exp (12 * Real.sqrt m / (2 * t₁) * ‖x‖) *
            referenceDensity m t x) * (referenceDensity m t x)⁻¹ :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = Real.exp (36 * m / (2 * t₁)) * Real.exp (12 * Real.sqrt m / (2 * t₁) * ‖x‖) := by
          field_simp
  simpa using hfinal

/-- The `t`-derivative of the rescaled likelihood weight. -/
theorem deriv_likelihoodWeight_div (hm : 1 ≤ m) (C : Book m) {K : ℝ}
    (ij : WordIndex m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    deriv (fun s => likelihoodWeight C s x ij / K) t
      = (likelihoodWeight C t x ij / K) *
        (kernelLogDeriv m (C ij : Euc m) t x - densityLogDeriv m t x) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  have hk := (tempered_kernel_shift m (C ij : Euc m)).hasDerivAt ht x
  have hD := (tempered_referenceDensity hm).hasDerivAt ht x
  have hDpos := referenceDensity_pos hm ht x
  have hkpos := gaussianKernel_pos ht (x - (C ij : Euc m))
  have hn : (0 : ℝ) < (cloudSize m ij.1 : ℝ) := by exact_mod_cast cloudSize_pos m ij.1
  have hden : HasDerivAt (fun s => (cloudSize m ij.1 : ℝ) * referenceDensity m s x)
      ((cloudSize m ij.1 : ℝ) * deriv (fun s => referenceDensity m s x) t) t := hD.const_mul _
  have hdenne : ((cloudSize m ij.1 : ℝ) * referenceDensity m t x) ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun s => likelihoodWeight C s x ij / K)
      ((deriv (fun s => gaussianKernel m s (x - (C ij : Euc m))) t *
            ((cloudSize m ij.1 : ℝ) * referenceDensity m t x) -
          gaussianKernel m t (x - (C ij : Euc m)) *
            ((cloudSize m ij.1 : ℝ) * deriv (fun s => referenceDensity m s x) t)) /
        ((cloudSize m ij.1 : ℝ) * referenceDensity m t x) ^ 2 / K) t :=
    (hk.div hden hdenne).div_const K
  rw [hdiv.deriv, kernelLogDeriv, densityLogDeriv, likelihoodWeight]
  field_simp

/-- **The suppression factor is bounded, with all its derivatives.** -/
theorem tempered_suppression (hm : 1 ≤ m) (C : Book m) {K : ℝ}
    (ij : WordIndex m) :
    Tempered (fun _ (_ : Euc m) => (1 : ℝ))
      (fun t x => 1 - cutoff (likelihoodWeight C t x ij / K)) := by
  have hξ : Tempered (fun t (x : Euc m) => gaussianKernel m t (x - (C ij : Euc m)) *
      (referenceDensity m t x)⁻¹) (fun t x => likelihoodWeight C t x ij / K) := by
    have h := (tempered_likelihoodWeight hm C ij).mul (Tempered.const (K⁻¹ : ℝ))
    refine (h.congr fun t ht x => ?_).congr_weight fun t x => by ring
    rw [div_eq_mul_inv]
  have hg : Tempered (fun _ (_ : Euc m) => (1 : ℝ))
      (fun t x => kernelLogDeriv m (C ij : Euc m) t x - densityLogDeriv m t x) :=
    (tempered_kernelLogDeriv m (C ij : Euc m)).sub (tempered_densityLogDeriv hm)
  have h := tempered_cutoffPsi (ξ := fun t x => likelihoodWeight C t x ij / K)
    hξ.smooth (fun t ht x => deriv_likelihoodWeight_div hm C ij ht x) hg 0
  exact h.congr fun t _ x => cutoffPsi_zero _

/-- The posterior residual is bounded, with all its derivatives. -/
theorem tempered_posteriorResidual (hm : 1 ≤ m) (C : Book m) (ij : WordIndex m) :
    Tempered (fun _ (_ : Euc m) => (1 : ℝ)) (fun t x => posteriorResidual C t x ij) := by
  have h := (Tempered.const (X := Euc m) ((C ij : Euc m))).sub (tempered_referenceMean hm)
  refine (h.congr fun t _ x => rfl).congr_weight fun t x => by norm_num

/-! ### The loss integrand -/

/-- The sum of the codebook kernels: the weight the derivative bounds are
measured against. -/
noncomputable def kernelSum (C : Book m) (t : ℝ) (x : Euc m) : ℝ :=
  ∑ ij : WordIndex m, gaussianKernel m t (x - (C ij : Euc m))

/-- The numerator of `lossIntegrand` after clearing the reciprocal density. -/
noncomputable def numTilde (C : Book m) (K t : ℝ) (x : Euc m) : Euc m :=
  ∑ ij : WordIndex m, (gaussianKernel m t (x - (C ij : Euc m)) / (cloudSize m ij.1 : ℝ) *
    (1 - cutoff (likelihoodWeight C t x ij / K))) • posteriorResidual C t x ij

theorem kernelSum_nonneg (C : Book m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    0 ≤ kernelSum C t x :=
  Finset.sum_nonneg fun _ _ => (gaussianKernel_pos ht _).le

theorem tempered_numTilde (hm : 1 ≤ m) (C : Book m) {K : ℝ} :
    Tempered (kernelSum C) (numTilde C K) := by
  classical
  refine Tempered.sum Finset.univ (fun t ht x => kernelSum_nonneg C ht x) fun ij _ => ?_
  have hker := tempered_kernel_shift m (C ij : Euc m)
  have hc := (Tempered.const ((cloudSize m ij.1 : ℝ)⁻¹)).mul hker
  have hcs := hc.mul (tempered_suppression hm C (K := K) ij)
  have hterm := hcs.smul (tempered_posteriorResidual hm C ij)
  refine (hterm.congr fun t ht x => ?_).mono fun t ht x => ?_
  · congr 1
    ring
  · simp only [one_mul, mul_one]
    exact Finset.single_le_sum
      (f := fun ij : WordIndex m => gaussianKernel m t (x - (C ij : Euc m)))
      (fun i _ => (gaussianKernel_pos ht _).le) (Finset.mem_univ ij)

theorem tempered_likelihoodRatio (hm : 1 ≤ m) (C : Book m) (beta : ℝ) :
    Tempered (fun _ (_ : Euc m) => (1 : ℝ)) (fun t x => likelihoodRatio C beta t x) := by
  classical
  have hsum : Tempered (fun _ (_ : Euc m) => (1 : ℝ))
      (fun t x => ∑ ij : WordIndex m, likelihoodWeight C t x ij) :=
    Tempered.sum Finset.univ (fun _ _ _ => zero_le_one)
      fun ij _ => tempered_likelihoodWeight_one hm C ij
  have h2 : Tempered (fun _ (_ : Euc m) => (1 : ℝ))
      (fun t x => omega m beta * ∑ ij : WordIndex m, likelihoodWeight C t x ij) :=
    ((Tempered.const (omega m beta)).mul hsum).congr_weight fun t x => by norm_num
  have h := (Tempered.const (X := Euc m) (1 - beta)).add h2
  exact h.congr fun t _ x => rfl

theorem tempered_inv_likelihoodRatio (hm : 1 ≤ m) (C : Book m) {beta : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) :
    Tempered (fun _ (_ : Euc m) => (1 : ℝ)) (fun t x => (likelihoodRatio C beta t x)⁻¹) := by
  have hLhalf : ∀ t, 0 < t → ∀ x, 1 / 2 ≤ likelihoodRatio C beta t x :=
    fun t ht x => half_le_likelihoodRatio hm C hbeta hbeta' ht x
  have hLpos : ∀ t, 0 < t → ∀ x, 0 < likelihoodRatio C beta t x := fun t ht x =>
    lt_of_lt_of_le (by norm_num) (hLhalf t ht x)
  have hself : Tempered (fun t (x : Euc m) => likelihoodRatio C beta t x)
      (fun t x => likelihoodRatio C beta t x) := by
    refine (tempered_likelihoodRatio hm C beta).mono_exp (fun t ht x => (hLpos t ht x).le) ?_
    intro t₁ t₂ ht₁
    refine ⟨2, 0, by norm_num, le_rfl, fun t ht x => ?_⟩
    have := hLhalf t (lt_of_lt_of_le ht₁ ht.1) x
    rw [zero_mul, Real.exp_zero]
    nlinarith
  refine (Tempered.inv hLpos hself).mono_exp (fun _ _ _ => zero_le_one) ?_
  intro t₁ t₂ ht₁
  refine ⟨2, 0, by norm_num, le_rfl, fun t ht x => ?_⟩
  have hhalf := hLhalf t (lt_of_lt_of_le ht₁ ht.1) x
  rw [zero_mul, Real.exp_zero]
  have : (likelihoodRatio C beta t x)⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) hhalf
  calc (likelihoodRatio C beta t x)⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := this
    _ = 2 := by norm_num
    _ = 2 * 1 * 1 := by ring

/-- The numerator with the density cleared. -/
theorem numTilde_eq (hm : 1 ≤ m) (C : Book m) {K t : ℝ} (ht : 0 < t) (x : Euc m) :
    numTilde C K t x = referenceDensity m t x • removedNumerator C K t x := by
  classical
  rw [numTilde, removedNumerator, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [smul_smul]
  congr 1
  have hD := (referenceDensity_pos hm ht x).ne'
  have hn : ((cloudSize m ij.1 : ℝ)) ≠ 0 := by exact_mod_cast (cloudSize_pos m ij.1).ne'
  rw [likelihoodWeight]
  field_simp

/-- `lossIntegrand` with the cancellation made explicit. -/
theorem lossIntegrand_eq (hm : 1 ≤ m) (C : Book m) {beta K t : ℝ} (ht : 0 < t) (x : Euc m) :
    lossIntegrand C beta K t x =
      ‖numTilde C K t x‖ ^ 2 * (referenceDensity m t x)⁻¹ *
        (likelihoodRatio C beta t x)⁻¹ := by
  have hD := referenceDensity_pos hm ht x
  rw [numTilde_eq hm C ht x, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hD,
    lossIntegrand]
  field_simp

/-- **Every `t`-derivative of `lossIntegrand` is bounded by
`C e^{b‖x‖} (∑ kernels)² / referenceDensity`.** -/
theorem tempered_lossIntegrand (hm : 1 ≤ m) (C : Book m) {beta K : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) :
    Tempered (fun t (x : Euc m) =>
        kernelSum C t x * kernelSum C t x * (referenceDensity m t x)⁻¹)
      (fun t x => lossIntegrand C beta K t x) := by
  have h1 := (tempered_numTilde hm C (K := K)).normSq
  have h2 := h1.mul (tempered_inv_referenceDensity hm)
  have h3 := h2.mul (tempered_inv_likelihoodRatio hm C hbeta hbeta')
  refine (h3.congr fun t ht x => (lossIntegrand_eq hm C ht x).symm).congr_weight fun t x => by
    ring

/-! ### The dominating Gaussian -/

theorem kernelSum_le_envelope (C : Book m) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂)
    {t : ℝ} (htl : t₁ ≤ t) (htr : t ≤ t₂) (x : Euc m) :
    kernelSum C t x ≤ (Fintype.card (WordIndex m) : ℝ) *
      ((2 * Real.pi * t₁) ^ (-(m : ℝ) / 2) * Real.exp (9 * m / (2 * t₂))) *
        Real.exp (-‖x‖ ^ 2 / (4 * t₂)) := by
  classical
  have ht2 : 0 < t₂ := lt_of_lt_of_le ht₁ ht₂
  have hterm : ∀ ij : WordIndex m, gaussianKernel m t (x - (C ij : Euc m)) ≤
      (2 * Real.pi * t₁) ^ (-(m : ℝ) / 2) * Real.exp (9 * m / (2 * t₂)) *
        Real.exp (-‖x‖ ^ 2 / (4 * t₂)) := by
    intro ij
    have hny := norm_word (C ij)
    have hsq : ‖(C ij : Euc m)‖ ^ 2 ≤ 9 * m := by
      have h0 : (0 : ℝ) ≤ 3 * Real.sqrt m := by positivity
      nlinarith [norm_nonneg ((C ij : Euc m)), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
    refine (gaussianKernel_le_envelope ht₁ ht₂ htl htr x (C ij : Euc m)).trans ?_
    have hmono : Real.exp (‖(C ij : Euc m)‖ ^ 2 / (2 * t₂)) ≤ Real.exp (9 * m / (2 * t₂)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hsq (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono (by positivity)) (Real.exp_pos _).le
  calc kernelSum C t x ≤ ∑ _ij : WordIndex m,
        (2 * Real.pi * t₁) ^ (-(m : ℝ) / 2) * Real.exp (9 * m / (2 * t₂)) *
          Real.exp (-‖x‖ ^ 2 / (4 * t₂)) := Finset.sum_le_sum fun ij _ => hterm ij
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem kernelSum_mul_inv_referenceDensity_le (hm : 1 ≤ m) (C : Book m) {t₁ : ℝ}
    (ht₁ : 0 < t₁) {t : ℝ} (ht : t₁ ≤ t) (x : Euc m) :
    kernelSum C t x * (referenceDensity m t x)⁻¹ ≤ (Fintype.card (WordIndex m) : ℝ) *
      Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) := by
  classical
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht
  have hD := referenceDensity_pos hm ht0 x
  have hterm : ∀ ij : WordIndex m, gaussianKernel m t (x - (C ij : Euc m)) *
      (referenceDensity m t x)⁻¹ ≤
        Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) := by
    intro ij
    have hbd := gaussianKernel_le_mul_referenceDensity hm ht₁ ht (x := x)
      (c := (C ij : Euc m)) (norm_word (C ij))
    calc gaussianKernel m t (x - (C ij : Euc m)) * (referenceDensity m t x)⁻¹
        ≤ (Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) *
            referenceDensity m t x) * (referenceDensity m t x)⁻¹ :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) := by field_simp
  rw [kernelSum, Finset.sum_mul]
  calc ∑ ij : WordIndex m, gaussianKernel m t (x - (C ij : Euc m)) * (referenceDensity m t x)⁻¹
      ≤ ∑ _ij : WordIndex m, Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁)) :=
        Finset.sum_le_sum fun ij _ => hterm ij
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### The dominated derivative family -/

/-- **A fixed integrable Gaussian dominates every `t`-derivative of
`lossIntegrand`, uniformly over a compact range of noise variances.** -/
theorem exists_bound_iteratedDeriv_lossIntegrand (hm : 1 ≤ m) (C : Book m) {beta K : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : t₁ ≤ t₂) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc t₁ t₂, ∀ x : Euc m,
      ‖iteratedDeriv k (fun s => lossIntegrand C beta K s x) t‖ ≤
        A * Real.exp (-‖x‖ ^ 2 / (8 * t₂)) := by
  obtain ⟨C₀, b₀, hC₀, hb₀, hbd⟩ :=
    (tempered_lossIntegrand hm C hbeta hbeta' (K := K)).bound t₁ t₂ ht₁ k
  have ht2 : 0 < t₂ := lt_of_lt_of_le ht₁ ht₂
  set N : ℝ := (Fintype.card (WordIndex m) : ℝ) with hN
  set P : ℝ := (2 * Real.pi * t₁) ^ (-(m : ℝ) / 2) * Real.exp (9 * m / (2 * t₂)) with hP
  set B : ℝ := 12 * Real.sqrt m / (2 * t₁) with hB
  have hNnn : 0 ≤ N := by positivity
  have hPnn : 0 ≤ P := by positivity
  have hBnn : 0 ≤ B := by positivity
  refine ⟨C₀ * (N * P) * (N * Real.exp (36 * m / (2 * t₁))) *
    Real.exp (2 * (b₀ + B) ^ 2 * t₂), by positivity, fun t ht x => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht.1
  have hkS := kernelSum_le_envelope C ht₁ ht₂ ht.1 ht.2 x
  have hratio := kernelSum_mul_inv_referenceDensity_le hm C ht₁ ht.1 x
  have hsplit : Real.exp ((12 * Real.sqrt m * ‖x‖ + 36 * m) / (2 * t₁))
      = Real.exp (36 * m / (2 * t₁)) * Real.exp (B * ‖x‖) := by
    rw [← Real.exp_add, hB]
    congr 1
    field_simp
    ring
  rw [hsplit] at hratio
  have hweight : kernelSum C t x * kernelSum C t x * (referenceDensity m t x)⁻¹
      ≤ (N * P * Real.exp (-‖x‖ ^ 2 / (4 * t₂))) *
        (N * (Real.exp (36 * m / (2 * t₁)) * Real.exp (B * ‖x‖))) := by
    have heq : kernelSum C t x * kernelSum C t x * (referenceDensity m t x)⁻¹
        = kernelSum C t x * (kernelSum C t x * (referenceDensity m t x)⁻¹) := by ring
    rw [heq]
    refine mul_le_mul hkS hratio ?_ ?_
    · exact mul_nonneg (kernelSum_nonneg C ht0 x)
        (inv_nonneg.2 (referenceDensity_pos hm ht0 x).le)
    · positivity
  have hmain := hbd t ht x
  have hCe : (0 : ℝ) ≤ C₀ * Real.exp (b₀ * ‖x‖) := by positivity
  have habs := exp_mul_envelope_le (b := b₀ + B) ht2 x
  calc ‖iteratedDeriv k (fun s => lossIntegrand C beta K s x) t‖
      ≤ C₀ * Real.exp (b₀ * ‖x‖) *
          (kernelSum C t x * kernelSum C t x * (referenceDensity m t x)⁻¹) := hmain
    _ ≤ C₀ * Real.exp (b₀ * ‖x‖) * ((N * P * Real.exp (-‖x‖ ^ 2 / (4 * t₂))) *
          (N * (Real.exp (36 * m / (2 * t₁)) * Real.exp (B * ‖x‖)))) :=
        mul_le_mul_of_nonneg_left hweight hCe
    _ = C₀ * (N * P) * (N * Real.exp (36 * m / (2 * t₁))) *
          (Real.exp ((b₀ + B) * ‖x‖) * Real.exp (-‖x‖ ^ 2 / (4 * t₂))) := by
        rw [add_mul, Real.exp_add]
        ring
    _ ≤ C₀ * (N * P) * (N * Real.exp (36 * m / (2 * t₁))) *
          (Real.exp (2 * (b₀ + B) ^ 2 * t₂) * Real.exp (-‖x‖ ^ 2 / (8 * t₂))) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := by ring

/-- **The integral of the loss integrand is `C^∞` at positive noise
variances.** -/
theorem contDiffOn_integral_lossIntegrand (hm : 1 ≤ m) (C : Book m) {beta K : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (fun t => ∫ x, lossIntegrand C beta K t x ∂volume) (Ioi 0) := by
  classical
  have hT := tempered_lossIntegrand hm C hbeta hbeta' (K := K)
  have hmeas0 : ∀ s : ℝ, 0 < s →
      StronglyMeasurable (fun x : Euc m => lossIntegrand C beta K s x) := by
    intro s _
    refine Measurable.stronglyMeasurable ?_
    exact (measurable_lossIntegrand hm beta K).comp
      (show Measurable (fun x : Euc m => (C, (s, x))) from by fun_prop)
  set φ : ℕ → ℝ → Euc m → ℝ := fun k t x =>
    if 0 < t then iteratedDeriv k (fun s => lossIntegrand C beta K s x) t else 0 with hφ
  have hmeasφ : ∀ (k : ℕ) (t : ℝ), AEStronglyMeasurable (φ k t) volume := by
    intro k t
    by_cases ht : 0 < t
    · have h := stronglyMeasurable_iteratedDeriv_param
        (f := fun s (x : Euc m) => lossIntegrand C beta K s x) (fun x => hT.smooth x)
        hmeas0 k ht
      simpa [hφ, ht] using h.aestronglyMeasurable
    · simpa [hφ, ht] using
        (stronglyMeasurable_const (α := Euc m) (b := (0 : ℝ))).aestronglyMeasurable
  have hfam : IsDominatedDerivFamily (volume : Measure (Euc m)) (Ioi 0) φ := by
    refine ⟨hmeasφ, ?_, ?_⟩
    · intro k x t ht
      have ht0 : (0 : ℝ) < t := ht
      have hval : φ (k + 1) t x
          = iteratedDeriv (k + 1) (fun s => lossIntegrand C beta K s x) t := by
        simp [hφ, ht0]
      rw [hval]
      refine (hasDerivAt_iteratedDeriv isOpen_Ioi (hT.smooth x) ht k).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht0] with s hs
      have hs0 : (0 : ℝ) < s := hs
      simp [hφ, hs0]
    · intro k t₀ ht₀
      have ht₀0 : (0 : ℝ) < t₀ := ht₀
      obtain ⟨A, hA, hbd⟩ := exists_bound_iteratedDeriv_lossIntegrand hm C hbeta hbeta'
        (K := K) (t₁ := t₀ / 2) (t₂ := 2 * t₀) (by positivity) (by linarith) k
      refine ⟨t₀ / 2, by positivity, ?_,
        fun x => A * Real.exp (-‖x‖ ^ 2 / (8 * (2 * t₀))),
        (integrable_envelope8 (m := m) (by positivity)).const_mul A, ?_⟩
      · intro s hs
        have hd : |s - t₀| < t₀ / 2 := by simpa [Real.dist_eq] using hs
        have hd' := abs_lt.1 hd
        exact show (0 : ℝ) < s by linarith [hd'.1]
      · filter_upwards with x s hs
        have hd : |s - t₀| < t₀ / 2 := by simpa [Real.dist_eq] using hs
        have hd' := abs_lt.1 hd
        have hs1 : t₀ / 2 ≤ s := by linarith [hd'.1]
        have hs2 : s ≤ 2 * t₀ := by linarith [hd'.2]
        have hs0 : (0 : ℝ) < s := by linarith
        have hval : φ k s x = iteratedDeriv k (fun r => lossIntegrand C beta K r x) s := by
          simp [hφ, hs0]
        rw [hval]
        exact hbd s ⟨hs1, hs2⟩ x
  have hcd := hfam.contDiffOn_integral isOpen_Ioi 0
  refine hcd.congr fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [hφ, ht0]

/-- **M7.6e: the integrated loss is `C^∞` at positive noise variances.** -/
theorem contDiffOn_loss (hm : 1 ≤ m) (C : Book m) {beta K t0 : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) (ht0 : 0 ≤ t0) :
    ContDiffOn ℝ ∞ (loss C beta K t0) (Ioi 0) := by
  have hint := contDiffOn_integral_lossIntegrand hm C hbeta hbeta' (K := K)
  have hden : ContDiffOn ℝ ∞ (fun t : ℝ => (omega m beta) ^ 2 / (t + t0)) (Ioi 0) := by
    refine ContDiffOn.div contDiffOn_const (contDiffOn_id.add contDiffOn_const) fun t ht => ?_
    have ht0' : (0 : ℝ) < t := ht
    positivity
  exact hden.mul hint

/-- The form the dense oracle asks for. -/
theorem contDiffAt_loss (hm : 1 ≤ m) (C : Book m) {beta K t0 : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) (ht0 : 0 ≤ t0)
    {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ (loss C beta K t0) t :=
  (contDiffOn_loss (K := K) hm C hbeta hbeta' ht0).contDiffAt (Ioi_mem_nhds ht)

end DiffusionLower.Dense



