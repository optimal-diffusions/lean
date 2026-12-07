import DiffusionLower.Smoothness.TemperedIntegral
import DiffusionLower.Smoothness.Reference

/-!
# The Gaussian kernel and the reference cloud in the growth class

Milestone M7.6e.  The Gaussian kernel is bounded relative to itself: its
logarithmic `t`-derivative is `‖z‖²/(2t²) - m/(2t)`, which is bounded by
`C e^{b‖z‖}` on every compact range of noise variances, so
`Tempered.of_logDeriv` applies.  Integrating that bound over the public ball
gives the same statement for `referenceDensity`, and `Tempered.inv` then gives
it for the reciprocal density — the pole whose order has to stay put.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace DiffusionLower

variable {m : ℕ}

/-! ### An elementary exponential bound -/

/-- `r² ≤ 4 e^r` for `r ≥ 0`: the only growth comparison the class needs. -/
theorem sq_le_four_mul_exp {r : ℝ} (hr : 0 ≤ r) : r ^ 2 ≤ 4 * Real.exp r := by
  have h := Real.add_one_le_exp (r / 2)
  have hpos : (0 : ℝ) < Real.exp (r / 2) := Real.exp_pos _
  have hsq : Real.exp r = Real.exp (r / 2) * Real.exp (r / 2) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [h, hpos, hsq]

/-! ### The Gaussian kernel -/

/-- The kernel is smooth in the noise variance. -/
theorem contDiffOn_gaussianKernel_time (m : ℕ) (z : Euc m) :
    ContDiffOn ℝ ∞ (fun s => gaussianKernel m s z) (Ioi 0) := by
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  refine ContDiffAt.contDiffWithinAt ?_
  have hmap : ContDiffAt ℝ ∞ (fun s : ℝ => ((s, z) : ℝ × Euc m)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  exact (contDiffAt_gaussianKernel (q := (t, z)) ht0).comp t hmap

/-- The logarithmic `t`-derivative of the Gaussian kernel. -/
theorem hasDerivAt_gaussianKernel {t : ℝ} (ht : 0 < t) (z : Euc m) :
    HasDerivAt (fun s => gaussianKernel m s z)
      (gaussianKernel m t z * (‖z‖ ^ 2 / (2 * t ^ 2) - m / (2 * t))) t := by
  have hb : (0 : ℝ) < 2 * Real.pi * t := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun s : ℝ => Real.log (2 * Real.pi * s)) (1 / t) t := by
    have h := h1.log hb.ne'
    refine h.congr_deriv ?_
    field_simp
  have h3 : HasDerivAt (fun s : ℝ => Real.log (2 * Real.pi * s) * (-(m : ℝ) / 2))
      (1 / t * (-(m : ℝ) / 2)) t := h2.mul_const _
  have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hinv : HasDerivAt (fun s : ℝ => (2 * s)⁻¹) (-2 / (2 * t) ^ 2) t :=
    hlin.inv (by positivity)
  have h4 : HasDerivAt (fun s : ℝ => -‖z‖ ^ 2 / (2 * s)) (‖z‖ ^ 2 / (2 * t ^ 2)) t := by
    have h := hinv.const_mul (-‖z‖ ^ 2)
    have hfun : (fun s : ℝ => -‖z‖ ^ 2 * (2 * s)⁻¹) = fun s : ℝ => -‖z‖ ^ 2 / (2 * s) := by
      funext s; rw [div_eq_mul_inv]
    rw [hfun] at h
    refine h.congr_deriv ?_
    field_simp
  have hexp : HasDerivAt
      (fun s : ℝ => Real.exp (Real.log (2 * Real.pi * s) * (-(m : ℝ) / 2) + -‖z‖ ^ 2 / (2 * s)))
      (Real.exp (Real.log (2 * Real.pi * t) * (-(m : ℝ) / 2) + -‖z‖ ^ 2 / (2 * t)) *
        (1 / t * (-(m : ℝ) / 2) + ‖z‖ ^ 2 / (2 * t ^ 2))) t := (h3.add h4).exp
  have hval : Real.exp (Real.log (2 * Real.pi * t) * (-(m : ℝ) / 2) + -‖z‖ ^ 2 / (2 * t))
      = gaussianKernel m t z := by
    rw [Real.exp_add, gaussianKernel, Real.rpow_def_of_pos hb]
  refine (hexp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs0 : (0 : ℝ) < s := hs
    have hbs : (0 : ℝ) < 2 * Real.pi * s := by positivity
    rw [Real.exp_add, gaussianKernel, Real.rpow_def_of_pos hbs]
  · rw [hval]
    ring

/-- The Gaussian kernel at a displaced point, as a function of the pair. -/
noncomputable def kernelPair (m : ℕ) (t : ℝ) (p : Euc m × Euc m) : ℝ :=
  gaussianKernel m t (p.1 - p.2)

theorem kernelPair_pos {t : ℝ} (ht : 0 < t) (p : Euc m × Euc m) : 0 < kernelPair m t p :=
  gaussianKernel_pos ht _

theorem norm_sub_le_two_mul_norm (p : Euc m × Euc m) : ‖p.1 - p.2‖ ≤ 2 * ‖p‖ := by
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
    _ ≤ 2 * ‖p‖ := by linarith

/-- The logarithmic derivative of a displaced kernel lies in the class. -/
theorem tempered_shift_logDeriv {X : Type*} [NormedAddCommGroup X] (m : ℕ) (z : X → Euc m)
    {a : ℝ} (ha : 0 ≤ a) (hz : ∀ x, ‖z x‖ ≤ a + 2 * ‖x‖) :
    Tempered (fun _ (_ : X) => (1 : ℝ))
      (fun t x => ‖z x‖ ^ 2 / (2 * t ^ 2) - (m : ℝ) / (2 * t)) := by
  have hsq : Tempered (fun _ (_ : X) => (1 : ℝ)) (fun (_ : ℝ) (x : X) => ‖z x‖ ^ 2 / 2) := by
    refine Tempered.of_timeIndep (C := 4 * (a ^ 2 + 16)) (b := 2) (by positivity) (by norm_num)
      fun x => ?_
    have hn : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
    have hzn : (0 : ℝ) ≤ ‖z x‖ := norm_nonneg _
    have hle := hz x
    have hz2 : ‖z x‖ ^ 2 ≤ (a + 2 * ‖x‖) ^ 2 := by nlinarith
    have hcross : (a + 2 * ‖x‖) ^ 2 ≤ 3 * a ^ 2 + 6 * ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg (a - ‖x‖)]
    have h4 : ‖x‖ ^ 2 ≤ 4 * Real.exp ‖x‖ := sq_le_four_mul_exp hn
    have hexp : Real.exp ‖x‖ ≤ Real.exp (2 * ‖x‖) := Real.exp_le_exp.2 (by linarith)
    have hE : (1 : ℝ) ≤ Real.exp (2 * ‖x‖) := Real.one_le_exp (by positivity)
    have hn2 : ‖x‖ ^ 2 ≤ 4 * Real.exp (2 * ‖x‖) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 hE), Real.exp_pos (2 * ‖x‖)]
  have hinv2 : Tempered (fun _ (_ : X) => (1 : ℝ)) (fun t (_ : X) => t⁻¹ * t⁻¹) := by
    have h := (Tempered.inv_time (X := X)).mul (Tempered.inv_time (X := X))
    exact h.congr_weight fun t x => by norm_num
  have hterm1 : Tempered (fun _ (_ : X) => (1 : ℝ))
      (fun t x => ‖z x‖ ^ 2 / 2 * (t⁻¹ * t⁻¹)) := by
    have h := hsq.mul hinv2
    exact h.congr_weight fun t x => by norm_num
  have hterm2 : Tempered (fun _ (_ : X) => (1 : ℝ)) (fun t (_ : X) => (m : ℝ) / 2 * t⁻¹) := by
    have hconst : Tempered (fun _ (_ : X) => (1 : ℝ))
        (fun (_ : ℝ) (_ : X) => (m : ℝ) / 2) := Tempered.const _
    have h := hconst.mul (Tempered.inv_time (X := X))
    exact h.congr_weight fun t x => by norm_num
  refine ((hterm1.sub hterm2).congr fun t ht x => ?_)
  have ht' : t ≠ 0 := ht.ne'
  field_simp

/-- **A displaced Gaussian kernel is bounded relative to itself.** -/
theorem tempered_kernel_of_shift {X : Type*} [NormedAddCommGroup X] (m : ℕ) (z : X → Euc m)
    {a : ℝ} (ha : 0 ≤ a) (hz : ∀ x, ‖z x‖ ≤ a + 2 * ‖x‖) :
    Tempered (fun t (x : X) => gaussianKernel m t (z x))
      (fun t x => gaussianKernel m t (z x)) := by
  refine Tempered.of_logDeriv (fun x => contDiffOn_gaussianKernel_time m (z x))
    (fun t ht x => gaussianKernel_pos ht _) (fun t ht x => ?_)
    (tempered_shift_logDeriv m z ha hz)
  exact (hasDerivAt_gaussianKernel ht (z x)).deriv

/-- The kernel of the pair, bounded relative to itself. -/
theorem tempered_kernelPair (m : ℕ) : Tempered (kernelPair m) (kernelPair m) :=
  tempered_kernel_of_shift m (fun p : Euc m × Euc m => p.1 - p.2) le_rfl
    fun p => by simpa using norm_sub_le_two_mul_norm p

/-- The kernel displaced by a fixed point, bounded relative to itself. -/
theorem tempered_kernel_shift (m : ℕ) (c : Euc m) :
    Tempered (fun t (x : Euc m) => gaussianKernel m t (x - c))
      (fun t x => gaussianKernel m t (x - c)) :=
  tempered_kernel_of_shift m (fun x : Euc m => x - c) (norm_nonneg c) fun x => by
    have := norm_sub_le x c
    have : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
    linarith [norm_sub_le x c]

/-! ### The reference cloud -/

section Reference

open _root_.DiffusionLower.Dense

/-- Integrals against the reference cloud, read on its ball-valued
representation. -/
theorem integral_reference_eq_wordLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (F : Euc m → E) (hF : Continuous F) :
    ∫ y, F y ∂(Cloud.reference m) = ∫ y, F ((y : Word m) : Euc m) ∂(wordLaw m) := by
  conv_lhs => rw [← map_wordLaw m]
  exact integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable

/-- The Gaussian kernel is continuous in the integration variable. -/
theorem continuous_kernel_word (m : ℕ) (t : ℝ) (x : Euc m) :
    Continuous fun y : Word m => gaussianKernel m t (x - (y : Euc m)) := by
  unfold gaussianKernel
  fun_prop

/-- A uniform bound for the kernel over a compact range of noise variances. -/
theorem gaussianKernel_le_const {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) {t : ℝ} (ht : t ∈ Icc t₁ t₂)
    (z : Euc m) : gaussianKernel m t z ≤ (2 * Real.pi * t₁) ^ (-(m : ℝ) / 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht.1
  have hpow : (2 * Real.pi * t) ^ (-(m : ℝ) / 2) ≤ (2 * Real.pi * t₁) ^ (-(m : ℝ) / 2) := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, ht.1]) ?_
    simp only [neg_div]
    exact neg_nonpos.2 (by positivity)
  have hexp : Real.exp (-‖z‖ ^ 2 / (2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
      (by positivity))
  calc gaussianKernel m t z
      = (2 * Real.pi * t) ^ (-(m : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t)) := rfl
    _ ≤ (2 * Real.pi * t) ^ (-(m : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (2 * Real.pi * t) ^ (-(m : ℝ) / 2) := mul_one _
    _ ≤ _ := hpow

/-- The kernel bound at a word, in the form `tempered_integral` asks for. -/
theorem tempered_kernel_word_bound (m : ℕ) (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (k : ℕ) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ t ∈ Icc t₁ t₂, ∀ (x : Euc m) (y : Word m),
      ‖iteratedDeriv k (fun s => gaussianKernel m s (x - (y : Euc m))) t‖ ≤
        C * Real.exp (b * ‖x‖) * gaussianKernel m t (x - (y : Euc m)) := by
  obtain ⟨C, b, hC, hb, hbd⟩ := (tempered_kernelPair m).bound t₁ t₂ ht₁ k
  refine ⟨C * Real.exp (b * (3 * Real.sqrt m)), b, by positivity, hb, fun t ht x y => ?_⟩
  have hpair := hbd t ht (x, (y : Euc m))
  have hnorm : ‖((x, (y : Euc m)) : Euc m × Euc m)‖ ≤ ‖x‖ + 3 * Real.sqrt m := by
    refine (norm_prod_le_iff.2 ⟨?_, ?_⟩)
    · have : (0 : ℝ) ≤ 3 * Real.sqrt m := by positivity
      linarith
    · have := norm_word y
      have : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
      linarith [norm_word y]
  refine hpair.trans ?_
  have hk : (0 : ℝ) ≤ gaussianKernel m t (x - (y : Euc m)) :=
    (gaussianKernel_pos (lt_of_lt_of_le ht₁ ht.1) _).le
  refine mul_le_mul_of_nonneg_right ?_ hk
  have hexp : Real.exp (b * ‖((x, (y : Euc m)) : Euc m × Euc m)‖)
      ≤ Real.exp (b * (‖x‖ + 3 * Real.sqrt m)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnorm hb)
  calc C * Real.exp (b * ‖((x, (y : Euc m)) : Euc m × Euc m)‖)
      ≤ C * Real.exp (b * (‖x‖ + 3 * Real.sqrt m)) := mul_le_mul_of_nonneg_left hexp hC
    _ = C * Real.exp (b * (3 * Real.sqrt m)) * Real.exp (b * ‖x‖) := by
        rw [mul_add, Real.exp_add]; ring

/-- **The reference smoothed density is bounded relative to itself.** -/
theorem tempered_referenceDensity (hm : 1 ≤ m) :
    Tempered (fun t (x : Euc m) => referenceDensity m t x)
      (fun t (x : Euc m) => referenceDensity m t x) := by
  have hprob : IsProbabilityMeasure (wordLaw m) := isProbabilityMeasure_wordLaw hm
  have hint : Tempered
      (fun t (x : Euc m) => ∫ y, gaussianKernel m t (x - (y : Euc m)) ∂(wordLaw m))
      (fun t (x : Euc m) => ∫ y, gaussianKernel m t (x - (y : Euc m)) ∂(wordLaw m)) := by
    refine tempered_integral (μ := wordLaw m)
      (fun x y => contDiffOn_gaussianKernel_time m (x - (y : Euc m)))
      (fun s _ x => (continuous_kernel_word m s x).stronglyMeasurable)
      (fun t ht x y => (gaussianKernel_pos ht _).le)
      (fun t _ x => (continuous_kernel_word m t x).stronglyMeasurable) ?_ ?_
    · intro t₁ t₂ ht₁ x
      exact ⟨(2 * Real.pi * t₁) ^ (-(m : ℝ) / 2), fun t ht y =>
        gaussianKernel_le_const ht₁ ht _⟩
    · intro t₁ t₂ ht₁ k
      exact tempered_kernel_word_bound m t₁ t₂ ht₁ k
  have heq : ∀ (t : ℝ) (x : Euc m),
      ∫ y, gaussianKernel m t (x - (y : Euc m)) ∂(wordLaw m) = referenceDensity m t x := by
    intro t x
    rw [referenceDensity, smoothedDensity,
      integral_reference_eq_wordLaw m (fun y => gaussianKernel m t (x - y))
        (by unfold gaussianKernel; fun_prop)]
  exact (hint.congr fun t _ x => heq t x).congr_weight heq

/-- **The reciprocal of the reference density stays in the class.** -/
theorem tempered_inv_referenceDensity (hm : 1 ≤ m) :
    Tempered (fun t (x : Euc m) => (referenceDensity m t x)⁻¹)
      (fun t (x : Euc m) => (referenceDensity m t x)⁻¹) :=
  Tempered.inv (fun _ ht x => referenceDensity_pos hm ht x) (tempered_referenceDensity hm)

/-- The unnormalized posterior first moment, bounded by the density. -/
theorem tempered_referenceNumerator (hm : 1 ≤ m) :
    Tempered (fun t (x : Euc m) => referenceDensity m t x)
      (fun t (x : Euc m) => ∫ y, gaussianKernel m t (x - y) • y ∂(Cloud.reference m)) := by
  have hprob : IsProbabilityMeasure (wordLaw m) := isProbabilityMeasure_wordLaw hm
  have hcont : ∀ (t : ℝ) (x : Euc m),
      Continuous fun y : Word m => gaussianKernel m t (x - (y : Euc m)) • (y : Euc m) := by
    intro t x
    exact (continuous_kernel_word m t x).smul continuous_subtype_val
  have hint : Tempered
      (fun t (x : Euc m) => ∫ y, gaussianKernel m t (x - (y : Euc m)) ∂(wordLaw m))
      (fun t (x : Euc m) =>
        ∫ y, gaussianKernel m t (x - (y : Euc m)) • (y : Euc m) ∂(wordLaw m)) := by
    refine tempered_integral (μ := wordLaw m)
      (fun x y => (contDiffOn_gaussianKernel_time m (x - (y : Euc m))).smul contDiffOn_const)
      (fun s _ x => (hcont s x).stronglyMeasurable)
      (fun t ht x y => (gaussianKernel_pos ht _).le)
      (fun t _ x => (continuous_kernel_word m t x).stronglyMeasurable) ?_ ?_
    · intro t₁ t₂ ht₁ x
      exact ⟨(2 * Real.pi * t₁) ^ (-(m : ℝ) / 2), fun t ht y =>
        gaussianKernel_le_const ht₁ ht _⟩
    · intro t₁ t₂ ht₁ k
      obtain ⟨C, b, hC, hb, hbd⟩ := tempered_kernel_word_bound m t₁ t₂ ht₁ k
      refine ⟨C * (3 * Real.sqrt m), b, by positivity, hb, fun t ht x y => ?_⟩
      have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht.1
      have hcd : ContDiffAt ℝ (k : WithTop ℕ∞)
          (fun s => gaussianKernel m s (x - (y : Euc m))) t :=
        ((contDiffOn_gaussianKernel_time m (x - (y : Euc m))).contDiffAt
          (Ioi_mem_nhds ht0)).of_le (by simp)
      rw [iteratedDeriv_smul_const hcd, norm_smul]
      have h1 := hbd t ht x y
      have h2 := norm_word y
      have hk : (0 : ℝ) ≤ gaussianKernel m t (x - (y : Euc m)) := (gaussianKernel_pos ht0 _).le
      calc ‖iteratedDeriv k (fun s => gaussianKernel m s (x - (y : Euc m))) t‖ *
            ‖(y : Euc m)‖
          ≤ (C * Real.exp (b * ‖x‖) * gaussianKernel m t (x - (y : Euc m))) *
              (3 * Real.sqrt m) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C * (3 * Real.sqrt m) * Real.exp (b * ‖x‖) *
              gaussianKernel m t (x - (y : Euc m)) := by ring
  have heqW : ∀ (t : ℝ) (x : Euc m),
      ∫ y, gaussianKernel m t (x - (y : Euc m)) ∂(wordLaw m) = referenceDensity m t x := by
    intro t x
    rw [referenceDensity, smoothedDensity,
      integral_reference_eq_wordLaw m (fun y => gaussianKernel m t (x - y))
        (by unfold gaussianKernel; fun_prop)]
  have heqF : ∀ (t : ℝ) (x : Euc m),
      ∫ y, gaussianKernel m t (x - (y : Euc m)) • (y : Euc m) ∂(wordLaw m)
        = ∫ y, gaussianKernel m t (x - y) • y ∂(Cloud.reference m) := by
    intro t x
    rw [integral_reference_eq_wordLaw m (fun y => gaussianKernel m t (x - y) • y)
      (by unfold gaussianKernel; fun_prop)]
  exact (hint.congr fun t _ x => heqF t x).congr_weight heqW

/-- **The reference posterior mean is bounded, with all its derivatives.** -/
theorem tempered_referenceMean (hm : 1 ≤ m) :
    Tempered (fun _ (_ : Euc m) => (1 : ℝ)) (fun t (x : Euc m) => referenceMean m t x) := by
  have hprob : IsProbabilityMeasure (Cloud.reference m) := Cloud.isProbabilityMeasure_reference hm
  have h := (tempered_inv_referenceDensity hm).smul (tempered_referenceNumerator hm)
  refine (h.congr ?_).mono ?_
  · intro t ht x
    exact (posteriorMean_eq_weighted_integral (Cloud.reference m) (memLp_id_reference hm) ht x).symm
  · intro t ht x
    rw [inv_mul_cancel₀ (referenceDensity_pos hm ht x).ne']

end Reference

end DiffusionLower
