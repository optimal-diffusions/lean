import DiffusionLower.Dense.RevisedTemperedReference
import DiffusionLower.Smoothness.LossDerivatives

/-!
# Time derivatives of the literal revised integrated loss

The numerator is multiplied by the true reference density before the
reciprocal is estimated, so Gaussian decay survives arbitrary derivatives on
compact positive variance intervals. No bounded-query assumption is made.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

variable {d M : ℕ}

private theorem norm_word_bound (x : Cloud.Revised.Word d) :
    ‖(x : Euc d)‖ ≤ 3*Real.sqrt d := by
  linarith [Cloud.Revised.norm_word x, Real.sqrt_nonneg (d:ℝ)]

theorem gaussianKernel_le_mul_referenceDensity (hd : 0 < d) {t₁ : ℝ} (ht₁ : 0 < t₁) {t : ℝ}
    (ht : t₁ ≤ t) {x c : Euc d} (hc : ‖c‖ ≤ 3 * Real.sqrt d) :
    gaussianKernel d t (x - c) ≤
      Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁)) * referenceDensity d t x := by
  have hprob := Cloud.Revised.isProbabilityMeasure_reference hd
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht
  have hint : Integrable (fun y => gaussianKernel d t (x - y)) (Cloud.Revised.reference d) :=
    PhysicalChannel.integrable_gaussianKernel _ ht0 x
  calc gaussianKernel d t (x - c)
      = ∫ _y, gaussianKernel d t (x - c) ∂(Cloud.Revised.reference d) := by simp
    _ ≤ ∫ y, Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁)) *
          gaussianKernel d t (x - y) ∂(Cloud.Revised.reference d) := by
        refine integral_mono_ae (integrable_const _) (hint.const_mul _) ?_
        filter_upwards [Cloud.Revised.ae_norm_reference_le d] with y hy
        exact gaussianKernel_le_mul_gaussianKernel ht₁ ht hc (by linarith [Real.sqrt_nonneg (d:ℝ)])
    _ = Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁)) * referenceDensity d t x := by
        rw [integral_const_mul]
        rfl

/-! ### The pieces of the loss integrand -/

/-- The logarithmic `t`-derivative of a codebook kernel. -/
noncomputable def kernelLogDeriv (d : ℕ) (c : Euc d) (t : ℝ) (x : Euc d) : ℝ :=
  deriv (fun s => gaussianKernel d s (x - c)) t * (gaussianKernel d t (x - c))⁻¹

/-- The logarithmic `t`-derivative of the reference density. -/
noncomputable def densityLogDeriv (d : ℕ) (t : ℝ) (x : Euc d) : ℝ :=
  deriv (fun s => referenceDensity d s x) t * (referenceDensity d t x)⁻¹

theorem tempered_kernelLogDeriv (d : ℕ) (c : Euc d) :
    Tempered (fun _ (_ : Euc d) => (1 : ℝ)) (kernelLogDeriv d c) := by
  have h1 := (tempered_kernel_shift d c).deriv
  have h2 := Tempered.inv (fun t ht x => gaussianKernel_pos ht (x - c))
    (tempered_kernel_shift d c)
  refine (h1.mul h2).mono fun t ht x => ?_
  rw [mul_inv_cancel₀ (gaussianKernel_pos ht (x - c)).ne']

theorem tempered_densityLogDeriv (hd : 0 < d) :
    Tempered (fun _ (_ : Euc d) => (1 : ℝ)) (densityLogDeriv d) := by
  have h1 := (tempered_referenceDensity hd).deriv
  have h2 := tempered_inv_referenceDensity hd
  refine (h1.mul h2).mono fun t ht x => ?_
  rw [mul_inv_cancel₀ (referenceDensity_pos hd ht x).ne']

/-- The likelihood weight, bounded by the ratio of the kernel to the density. -/
theorem tempered_likelihoodWeight (hd : 0 < d) (C : Book d M) (ij : WordIndex M) :
    Tempered (fun t (x : Euc d) => gaussianKernel d t (x - (C ij : Euc d)) *
        (referenceDensity d t x)⁻¹)
      (fun t x => likelihoodWeight C t x ij) := by
  have hn : ((cloudSize M ij.1 : ℝ)) ≠ 0 := by exact_mod_cast (cloudSize_pos M ij.1).ne'
  have hprod := (tempered_kernel_shift d (C ij : Euc d)).mul (tempered_inv_referenceDensity hd)
  have hscal := (Tempered.const ((cloudSize M ij.1 : ℝ)⁻¹)).mul hprod
  refine (hscal.congr fun t ht x => ?_).congr_weight fun t x => by ring
  rw [likelihoodWeight, div_eq_mul_inv, mul_inv]
  ring

/-- The likelihood weight is bounded, with all its derivatives. -/
theorem tempered_likelihoodWeight_one (hd : 0 < d) (C : Book d M) (ij : WordIndex M) :
    Tempered (fun _ (_ : Euc d) => (1 : ℝ)) (fun t x => likelihoodWeight C t x ij) := by
  refine (tempered_likelihoodWeight hd C ij).mono_exp (fun _ _ _ => zero_le_one) ?_
  intro t₁ t₂ ht₁
  refine ⟨Real.exp (36 * d / (2 * t₁)), 12 * Real.sqrt d / (2 * t₁), (Real.exp_pos _).le,
    by positivity, fun t ht x => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht.1
  have hD := referenceDensity_pos hd ht0 x
  have hbd := gaussianKernel_le_mul_referenceDensity hd ht₁ ht.1 (x := x)
    (c := (C ij : Euc d)) (norm_word_bound (C ij))
  have hsplit : Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁))
      = Real.exp (36 * d / (2 * t₁)) * Real.exp (12 * Real.sqrt d / (2 * t₁) * ‖x‖) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hsplit] at hbd
  have hfinal : gaussianKernel d t (x - (C ij : Euc d)) * (referenceDensity d t x)⁻¹
      ≤ Real.exp (36 * d / (2 * t₁)) * Real.exp (12 * Real.sqrt d / (2 * t₁) * ‖x‖) := by
    calc gaussianKernel d t (x - (C ij : Euc d)) * (referenceDensity d t x)⁻¹
        ≤ (Real.exp (36 * d / (2 * t₁)) * Real.exp (12 * Real.sqrt d / (2 * t₁) * ‖x‖) *
            referenceDensity d t x) * (referenceDensity d t x)⁻¹ :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = Real.exp (36 * d / (2 * t₁)) * Real.exp (12 * Real.sqrt d / (2 * t₁) * ‖x‖) := by
          field_simp
  simpa using hfinal

/-- The `t`-derivative of the rescaled likelihood weight. -/
theorem deriv_likelihoodWeight_div (hd : 0 < d) (C : Book d M) {K : ℝ}
    (ij : WordIndex M) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    deriv (fun s => likelihoodWeight C s x ij / K) t
      = (likelihoodWeight C t x ij / K) *
        (kernelLogDeriv d (C ij : Euc d) t x - densityLogDeriv d t x) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  have hk := (tempered_kernel_shift d (C ij : Euc d)).hasDerivAt ht x
  have hD := (tempered_referenceDensity hd).hasDerivAt ht x
  have hDpos := referenceDensity_pos hd ht x
  have hkpos := gaussianKernel_pos ht (x - (C ij : Euc d))
  have hn : (0 : ℝ) < (cloudSize M ij.1 : ℝ) := by exact_mod_cast cloudSize_pos M ij.1
  have hden : HasDerivAt (fun s => (cloudSize M ij.1 : ℝ) * referenceDensity d s x)
      ((cloudSize M ij.1 : ℝ) * deriv (fun s => referenceDensity d s x) t) t := hD.const_mul _
  have hdenne : ((cloudSize M ij.1 : ℝ) * referenceDensity d t x) ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun s => likelihoodWeight C s x ij / K)
      ((deriv (fun s => gaussianKernel d s (x - (C ij : Euc d))) t *
            ((cloudSize M ij.1 : ℝ) * referenceDensity d t x) -
          gaussianKernel d t (x - (C ij : Euc d)) *
            ((cloudSize M ij.1 : ℝ) * deriv (fun s => referenceDensity d s x) t)) /
        ((cloudSize M ij.1 : ℝ) * referenceDensity d t x) ^ 2 / K) t :=
    (hk.div hden hdenne).div_const K
  rw [hdiv.deriv, kernelLogDeriv, densityLogDeriv, likelihoodWeight]
  field_simp

/-- **The suppression factor is bounded, with all its derivatives.** -/
theorem tempered_suppression (hd : 0 < d) (C : Book d M) {K : ℝ}
    (ij : WordIndex M) :
    Tempered (fun _ (_ : Euc d) => (1 : ℝ))
      (fun t x => 1 - cutoff (likelihoodWeight C t x ij / K)) := by
  have hξ : Tempered (fun t (x : Euc d) => gaussianKernel d t (x - (C ij : Euc d)) *
      (referenceDensity d t x)⁻¹) (fun t x => likelihoodWeight C t x ij / K) := by
    have h := (tempered_likelihoodWeight hd C ij).mul (Tempered.const (K⁻¹ : ℝ))
    refine (h.congr fun t ht x => ?_).congr_weight fun t x => by ring
    rw [div_eq_mul_inv]
  have hg : Tempered (fun _ (_ : Euc d) => (1 : ℝ))
      (fun t x => kernelLogDeriv d (C ij : Euc d) t x - densityLogDeriv d t x) :=
    (tempered_kernelLogDeriv d (C ij : Euc d)).sub (tempered_densityLogDeriv hd)
  have h := tempered_cutoffPsi (ξ := fun t x => likelihoodWeight C t x ij / K)
    hξ.smooth (fun t ht x => deriv_likelihoodWeight_div hd C ij ht x) hg 0
  exact h.congr fun t _ x => cutoffPsi_zero _

/-- The posterior residual is bounded, with all its derivatives. -/
theorem tempered_posteriorResidual (hd : 0 < d) (C : Book d M) (ij : WordIndex M) :
    Tempered (fun _ (_ : Euc d) => (1 : ℝ)) (fun t x => posteriorResidual C t x ij) := by
  have h := (Tempered.const (X := Euc d) ((C ij : Euc d))).sub (tempered_referenceMean hd)
  refine (h.congr fun t _ x => rfl).congr_weight fun t x => by norm_num

/-! ### The loss integrand -/

/-- The sum of the codebook kernels: the weight the derivative bounds are
measured against. -/
noncomputable def kernelSum (C : Book d M) (t : ℝ) (x : Euc d) : ℝ :=
  ∑ ij : WordIndex M, gaussianKernel d t (x - (C ij : Euc d))

/-- The numerator of `lossIntegrand` after clearing the reciprocal density. -/
noncomputable def numTilde (C : Book d M) (K t : ℝ) (x : Euc d) : Euc d :=
  ∑ ij : WordIndex M, (gaussianKernel d t (x - (C ij : Euc d)) / (cloudSize M ij.1 : ℝ) *
    (1 - cutoff (likelihoodWeight C t x ij / K))) • posteriorResidual C t x ij

theorem kernelSum_nonneg (C : Book d M) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    0 ≤ kernelSum C t x :=
  Finset.sum_nonneg fun _ _ => (gaussianKernel_pos ht _).le

theorem tempered_numTilde (hd : 0 < d) (C : Book d M) {K : ℝ} :
    Tempered (kernelSum C) (numTilde C K) := by
  classical
  refine Tempered.sum Finset.univ (fun t ht x => kernelSum_nonneg C ht x) fun ij _ => ?_
  have hker := tempered_kernel_shift d (C ij : Euc d)
  have hc := (Tempered.const ((cloudSize M ij.1 : ℝ)⁻¹)).mul hker
  have hcs := hc.mul (tempered_suppression hd C (K := K) ij)
  have hterm := hcs.smul (tempered_posteriorResidual hd C ij)
  refine (hterm.congr fun t ht x => ?_).mono fun t ht x => ?_
  · congr 1
    ring
  · simp only [one_mul, mul_one]
    exact Finset.single_le_sum
      (f := fun ij : WordIndex M => gaussianKernel d t (x - (C ij : Euc d)))
      (fun i _ => (gaussianKernel_pos ht _).le) (Finset.mem_univ ij)

theorem tempered_likelihoodRatio (hd : 0 < d) (C : Book d M) (beta : ℝ) :
    Tempered (fun _ (_ : Euc d) => (1 : ℝ)) (fun t x => likelihoodRatio C beta t x) := by
  classical
  have hsum : Tempered (fun _ (_ : Euc d) => (1 : ℝ))
      (fun t x => ∑ ij : WordIndex M, likelihoodWeight C t x ij) :=
    Tempered.sum Finset.univ (fun _ _ _ => zero_le_one)
      fun ij _ => tempered_likelihoodWeight_one hd C ij
  have h2 : Tempered (fun _ (_ : Euc d) => (1 : ℝ))
      (fun t x => omega M beta * ∑ ij : WordIndex M, likelihoodWeight C t x ij) :=
    ((Tempered.const (omega M beta)).mul hsum).congr_weight fun t x => by norm_num
  have h := (Tempered.const (X := Euc d) (1 - beta)).add h2
  exact h.congr fun t _ x => rfl

theorem tempered_inv_likelihoodRatio (hd : 0 < d) (C : Book d M) {beta : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) :
    Tempered (fun _ (_ : Euc d) => (1 : ℝ)) (fun t x => (likelihoodRatio C beta t x)⁻¹) := by
  have hLhalf : ∀ t, 0 < t → ∀ x, 1 / 2 ≤ likelihoodRatio C beta t x :=
    fun t ht x => half_le_likelihoodRatio hd C hbeta hbeta' ht x
  have hLpos : ∀ t, 0 < t → ∀ x, 0 < likelihoodRatio C beta t x := fun t ht x =>
    lt_of_lt_of_le (by norm_num) (hLhalf t ht x)
  have hself : Tempered (fun t (x : Euc d) => likelihoodRatio C beta t x)
      (fun t x => likelihoodRatio C beta t x) := by
    refine (tempered_likelihoodRatio hd C beta).mono_exp (fun t ht x => (hLpos t ht x).le) ?_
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
theorem numTilde_eq (hd : 0 < d) (C : Book d M) {K t : ℝ} (ht : 0 < t) (x : Euc d) :
    numTilde C K t x = referenceDensity d t x • removedNumerator C K t x := by
  classical
  rw [numTilde, removedNumerator, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [smul_smul]
  congr 1
  have hD := (referenceDensity_pos hd ht x).ne'
  have hn : ((cloudSize M ij.1 : ℝ)) ≠ 0 := by exact_mod_cast (cloudSize_pos M ij.1).ne'
  rw [likelihoodWeight]
  field_simp

/-- `lossIntegrand` with the cancellation made explicit. -/
theorem lossIntegrand_eq (hd : 0 < d) (C : Book d M) {beta K t : ℝ} (ht : 0 < t) (x : Euc d) :
    lossIntegrand C beta K t x =
      ‖numTilde C K t x‖ ^ 2 * (referenceDensity d t x)⁻¹ *
        (likelihoodRatio C beta t x)⁻¹ := by
  have hD := referenceDensity_pos hd ht x
  rw [numTilde_eq hd C ht x, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hD,
    lossIntegrand]
  field_simp

/-- **Every `t`-derivative of `lossIntegrand` is bounded by
`C e^{b‖x‖} (∑ kernels)² / referenceDensity`.** -/
theorem tempered_lossIntegrand (hd : 0 < d) (C : Book d M) {beta K : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) :
    Tempered (fun t (x : Euc d) =>
        kernelSum C t x * kernelSum C t x * (referenceDensity d t x)⁻¹)
      (fun t x => lossIntegrand C beta K t x) := by
  have h1 := (tempered_numTilde hd C (K := K)).normSq
  have h2 := h1.mul (tempered_inv_referenceDensity hd)
  have h3 := h2.mul (tempered_inv_likelihoodRatio hd C hbeta hbeta')
  refine (h3.congr fun t ht x => (lossIntegrand_eq hd C ht x).symm).congr_weight fun t x => by
    ring

/-! ### The dominating Gaussian -/

theorem kernelSum_le_envelope (C : Book d M) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂)
    {t : ℝ} (htl : t₁ ≤ t) (htr : t ≤ t₂) (x : Euc d) :
    kernelSum C t x ≤ (Fintype.card (WordIndex M) : ℝ) *
      ((2 * Real.pi * t₁) ^ (-(d : ℝ) / 2) * Real.exp (9 * d / (2 * t₂))) *
        Real.exp (-‖x‖ ^ 2 / (4 * t₂)) := by
  classical
  have ht2 : 0 < t₂ := lt_of_lt_of_le ht₁ ht₂
  have hterm : ∀ ij : WordIndex M, gaussianKernel d t (x - (C ij : Euc d)) ≤
      (2 * Real.pi * t₁) ^ (-(d : ℝ) / 2) * Real.exp (9 * d / (2 * t₂)) *
        Real.exp (-‖x‖ ^ 2 / (4 * t₂)) := by
    intro ij
    have hny := norm_word_bound (C ij)
    have hsq : ‖(C ij : Euc d)‖ ^ 2 ≤ 9 * d := by
      have h0 : (0 : ℝ) ≤ 3 * Real.sqrt d := by positivity
      nlinarith [norm_nonneg ((C ij : Euc d)), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
    refine (gaussianKernel_le_envelope ht₁ ht₂ htl htr x (C ij : Euc d)).trans ?_
    have hmono : Real.exp (‖(C ij : Euc d)‖ ^ 2 / (2 * t₂)) ≤ Real.exp (9 * d / (2 * t₂)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hsq (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmono (by positivity)) (Real.exp_pos _).le
  calc kernelSum C t x ≤ ∑ _ij : WordIndex M,
        (2 * Real.pi * t₁) ^ (-(d : ℝ) / 2) * Real.exp (9 * d / (2 * t₂)) *
          Real.exp (-‖x‖ ^ 2 / (4 * t₂)) := Finset.sum_le_sum fun ij _ => hterm ij
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem kernelSum_mul_inv_referenceDensity_le (hd : 0 < d) (C : Book d M) {t₁ : ℝ}
    (ht₁ : 0 < t₁) {t : ℝ} (ht : t₁ ≤ t) (x : Euc d) :
    kernelSum C t x * (referenceDensity d t x)⁻¹ ≤ (Fintype.card (WordIndex M) : ℝ) *
      Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁)) := by
  classical
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht
  have hD := referenceDensity_pos hd ht0 x
  have hterm : ∀ ij : WordIndex M, gaussianKernel d t (x - (C ij : Euc d)) *
      (referenceDensity d t x)⁻¹ ≤
        Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁)) := by
    intro ij
    have hbd := gaussianKernel_le_mul_referenceDensity hd ht₁ ht (x := x)
      (c := (C ij : Euc d)) (norm_word_bound (C ij))
    calc gaussianKernel d t (x - (C ij : Euc d)) * (referenceDensity d t x)⁻¹
        ≤ (Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁)) *
            referenceDensity d t x) * (referenceDensity d t x)⁻¹ :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁)) := by field_simp
  rw [kernelSum, Finset.sum_mul]
  calc ∑ ij : WordIndex M, gaussianKernel d t (x - (C ij : Euc d)) * (referenceDensity d t x)⁻¹
      ≤ ∑ _ij : WordIndex M, Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁)) :=
        Finset.sum_le_sum fun ij _ => hterm ij
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### The dominated derivative family -/

/-- **A fixed integrable Gaussian dominates every `t`-derivative of
`lossIntegrand`, uniformly over a compact range of noise variances.** -/
theorem exists_bound_iteratedDeriv_lossIntegrand (hd : 0 < d) (C : Book d M) {beta K : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : t₁ ≤ t₂) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc t₁ t₂, ∀ x : Euc d,
      ‖iteratedDeriv k (fun s => lossIntegrand C beta K s x) t‖ ≤
        A * Real.exp (-‖x‖ ^ 2 / (8 * t₂)) := by
  obtain ⟨C₀, b₀, hC₀, hb₀, hbd⟩ :=
    (tempered_lossIntegrand hd C hbeta hbeta' (K := K)).bound t₁ t₂ ht₁ k
  have ht2 : 0 < t₂ := lt_of_lt_of_le ht₁ ht₂
  set N : ℝ := (Fintype.card (WordIndex M) : ℝ) with hN
  set P : ℝ := (2 * Real.pi * t₁) ^ (-(d : ℝ) / 2) * Real.exp (9 * d / (2 * t₂)) with hP
  set B : ℝ := 12 * Real.sqrt d / (2 * t₁) with hB
  have hNnn : 0 ≤ N := by positivity
  have hPnn : 0 ≤ P := by positivity
  have hBnn : 0 ≤ B := by positivity
  refine ⟨C₀ * (N * P) * (N * Real.exp (36 * d / (2 * t₁))) *
    Real.exp (2 * (b₀ + B) ^ 2 * t₂), by positivity, fun t ht x => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht.1
  have hkS := kernelSum_le_envelope C ht₁ ht₂ ht.1 ht.2 x
  have hratio := kernelSum_mul_inv_referenceDensity_le hd C ht₁ ht.1 x
  have hsplit : Real.exp ((12 * Real.sqrt d * ‖x‖ + 36 * d) / (2 * t₁))
      = Real.exp (36 * d / (2 * t₁)) * Real.exp (B * ‖x‖) := by
    rw [← Real.exp_add, hB]
    congr 1
    field_simp
    ring
  rw [hsplit] at hratio
  have hweight : kernelSum C t x * kernelSum C t x * (referenceDensity d t x)⁻¹
      ≤ (N * P * Real.exp (-‖x‖ ^ 2 / (4 * t₂))) *
        (N * (Real.exp (36 * d / (2 * t₁)) * Real.exp (B * ‖x‖))) := by
    have heq : kernelSum C t x * kernelSum C t x * (referenceDensity d t x)⁻¹
        = kernelSum C t x * (kernelSum C t x * (referenceDensity d t x)⁻¹) := by ring
    rw [heq]
    refine mul_le_mul hkS hratio ?_ ?_
    · exact mul_nonneg (kernelSum_nonneg C ht0 x)
        (inv_nonneg.2 (referenceDensity_pos hd ht0 x).le)
    · positivity
  have hmain := hbd t ht x
  have hCe : (0 : ℝ) ≤ C₀ * Real.exp (b₀ * ‖x‖) := by positivity
  have habs := exp_mul_envelope_le (b := b₀ + B) ht2 x
  calc ‖iteratedDeriv k (fun s => lossIntegrand C beta K s x) t‖
      ≤ C₀ * Real.exp (b₀ * ‖x‖) *
          (kernelSum C t x * kernelSum C t x * (referenceDensity d t x)⁻¹) := hmain
    _ ≤ C₀ * Real.exp (b₀ * ‖x‖) * ((N * P * Real.exp (-‖x‖ ^ 2 / (4 * t₂))) *
          (N * (Real.exp (36 * d / (2 * t₁)) * Real.exp (B * ‖x‖)))) :=
        mul_le_mul_of_nonneg_left hweight hCe
    _ = C₀ * (N * P) * (N * Real.exp (36 * d / (2 * t₁))) *
          (Real.exp ((b₀ + B) * ‖x‖) * Real.exp (-‖x‖ ^ 2 / (4 * t₂))) := by
        rw [add_mul, Real.exp_add]
        ring
    _ ≤ C₀ * (N * P) * (N * Real.exp (36 * d / (2 * t₁))) *
          (Real.exp (2 * (b₀ + B) ^ 2 * t₂) * Real.exp (-‖x‖ ^ 2 / (8 * t₂))) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := by ring

/-- **The integral of the loss integrand is `C^∞` at positive noise
variances.** -/
theorem contDiffOn_integral_lossIntegrand (hd : 0 < d) (C : Book d M) {beta K : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (fun t => ∫ x, lossIntegrand C beta K t x ∂volume) (Ioi 0) := by
  classical
  have hT := tempered_lossIntegrand hd C hbeta hbeta' (K := K)
  have hmeas0 : ∀ s : ℝ, 0 < s →
      StronglyMeasurable (fun x : Euc d => lossIntegrand C beta K s x) := by
    intro s _
    refine Measurable.stronglyMeasurable ?_
    exact (measurable_lossIntegrand hd beta K).comp
      (show Measurable (fun x : Euc d => (C, (s, x))) from by fun_prop)
  set φ : ℕ → ℝ → Euc d → ℝ := fun k t x =>
    if 0 < t then iteratedDeriv k (fun s => lossIntegrand C beta K s x) t else 0 with hφ
  have hmeasφ : ∀ (k : ℕ) (t : ℝ), AEStronglyMeasurable (φ k t) volume := by
    intro k t
    by_cases ht : 0 < t
    · have h := stronglyMeasurable_iteratedDeriv_param
        (f := fun s (x : Euc d) => lossIntegrand C beta K s x) (fun x => hT.smooth x)
        hmeas0 k ht
      simpa [hφ, ht] using h.aestronglyMeasurable
    · simpa [hφ, ht] using
        (stronglyMeasurable_const (α := Euc d) (b := (0 : ℝ))).aestronglyMeasurable
  have hfam : IsDominatedDerivFamily (volume : Measure (Euc d)) (Ioi 0) φ := by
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
      obtain ⟨A, hA, hbd⟩ := exists_bound_iteratedDeriv_lossIntegrand hd C hbeta hbeta'
        (K := K) (t₁ := t₀ / 2) (t₂ := 2 * t₀) (by positivity) (by linarith) k
      refine ⟨t₀ / 2, by positivity, ?_,
        fun x => A * Real.exp (-‖x‖ ^ 2 / (8 * (2 * t₀))),
        (integrable_envelope8 (m := d) (by positivity)).const_mul A, ?_⟩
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
theorem contDiffOn_loss (hd : 0 < d) (C : Book d M) {beta K : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (loss C beta K) (Ioi 0) := by
  have hint := contDiffOn_integral_lossIntegrand hd C hbeta hbeta' (K := K)
  have hden : ContDiffOn ℝ ∞ (fun t : ℝ => (omega M beta) ^ 2 / (t + 1)) (Ioi 0) := by
    refine ContDiffOn.div contDiffOn_const (contDiffOn_id.add contDiffOn_const) fun t ht => ?_
    have ht0' : (0 : ℝ) < t := ht
    positivity
  exact hden.mul hint

/-- The form the dense oracle asks for. -/
theorem contDiffAt_loss (hd : 0 < d) (C : Book d M) {beta K : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ (loss C beta K) t :=
  (contDiffOn_loss (K := K) hd C hbeta hbeta').contDiffAt (Ioi_mem_nhds ht)

end
end DiffusionLower.Dense.Revised
