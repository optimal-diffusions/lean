import DiffusionLower.Dense.RevisedOracleAgreement
import DiffusionLower.Smoothness.TemperedKernel

/-!
# Derivatives of the literal revised reference density and mean

Gaussian derivative envelopes are reused, but the expectation is over the
genuine joint conditional law on the revised radius-sqrt(d) public ball.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace DiffusionLower.Dense.Revised
noncomputable section

variable {d : ℕ}

theorem integral_reference_eq_wordLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (F : Euc d → E) (hF : Continuous F) :
    ∫ y, F y ∂(Cloud.Revised.reference d) = ∫ y, F ((y : Cloud.Revised.Word d) : Euc d) ∂(Cloud.Revised.wordLaw d) := by
  conv_lhs => rw [← Cloud.Revised.map_wordLaw d]
  exact integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable

/-- The Gaussian kernel is continuous in the integration variable. -/
theorem continuous_kernel_word (d : ℕ) (t : ℝ) (x : Euc d) :
    Continuous fun y : Cloud.Revised.Word d => gaussianKernel d t (x - (y : Euc d)) := by
  unfold gaussianKernel
  fun_prop

/-- The kernel bound at a word, in the form `tempered_integral` asks for. -/
theorem tempered_kernel_word_bound (d : ℕ) (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (k : ℕ) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ t ∈ Icc t₁ t₂, ∀ (x : Euc d) (y : Cloud.Revised.Word d),
      ‖iteratedDeriv k (fun s => gaussianKernel d s (x - (y : Euc d))) t‖ ≤
        C * Real.exp (b * ‖x‖) * gaussianKernel d t (x - (y : Euc d)) := by
  obtain ⟨C, b, hC, hb, hbd⟩ := (tempered_kernelPair d).bound t₁ t₂ ht₁ k
  refine ⟨C * Real.exp (b * (Real.sqrt d)), b, by positivity, hb, fun t ht x y => ?_⟩
  have hpair := hbd t ht (x, (y : Euc d))
  have hnorm : ‖((x, (y : Euc d)) : Euc d × Euc d)‖ ≤ ‖x‖ + Real.sqrt d := by
    refine (norm_prod_le_iff.2 ⟨?_, ?_⟩)
    · have : (0 : ℝ) ≤ Real.sqrt d := by positivity
      linarith
    · have := Cloud.Revised.norm_word y
      have : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
      linarith [Cloud.Revised.norm_word y]
  refine hpair.trans ?_
  have hk : (0 : ℝ) ≤ gaussianKernel d t (x - (y : Euc d)) :=
    (gaussianKernel_pos (lt_of_lt_of_le ht₁ ht.1) _).le
  refine mul_le_mul_of_nonneg_right ?_ hk
  have hexp : Real.exp (b * ‖((x, (y : Euc d)) : Euc d × Euc d)‖)
      ≤ Real.exp (b * (‖x‖ + Real.sqrt d)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnorm hb)
  calc C * Real.exp (b * ‖((x, (y : Euc d)) : Euc d × Euc d)‖)
      ≤ C * Real.exp (b * (‖x‖ + Real.sqrt d)) := mul_le_mul_of_nonneg_left hexp hC
    _ = C * Real.exp (b * (Real.sqrt d)) * Real.exp (b * ‖x‖) := by
        rw [mul_add, Real.exp_add]; ring

/-- **The reference smoothed density is bounded relative to itself.** -/
theorem tempered_referenceDensity (hd : 0 < d) :
    Tempered (fun t (x : Euc d) => referenceDensity d t x)
      (fun t (x : Euc d) => referenceDensity d t x) := by
  have hprob : IsProbabilityMeasure (Cloud.Revised.wordLaw d) := Cloud.Revised.isProbabilityMeasure_wordLaw hd
  have hint : Tempered
      (fun t (x : Euc d) => ∫ y, gaussianKernel d t (x - (y : Euc d)) ∂(Cloud.Revised.wordLaw d))
      (fun t (x : Euc d) => ∫ y, gaussianKernel d t (x - (y : Euc d)) ∂(Cloud.Revised.wordLaw d)) := by
    refine tempered_integral (μ := Cloud.Revised.wordLaw d)
      (fun x y => contDiffOn_gaussianKernel_time d (x - (y : Euc d)))
      (fun s _ x => (continuous_kernel_word d s x).stronglyMeasurable)
      (fun t ht x y => (gaussianKernel_pos ht _).le)
      (fun t _ x => (continuous_kernel_word d t x).stronglyMeasurable) ?_ ?_
    · intro t₁ t₂ ht₁ x
      exact ⟨(2 * Real.pi * t₁) ^ (-(d : ℝ) / 2), fun t ht y =>
        gaussianKernel_le_const ht₁ ht _⟩
    · intro t₁ t₂ ht₁ k
      exact tempered_kernel_word_bound d t₁ t₂ ht₁ k
  have heq : ∀ (t : ℝ) (x : Euc d),
      ∫ y, gaussianKernel d t (x - (y : Euc d)) ∂(Cloud.Revised.wordLaw d) = referenceDensity d t x := by
    intro t x
    rw [referenceDensity, smoothedDensity,
      integral_reference_eq_wordLaw d (fun y => gaussianKernel d t (x - y))
        (by unfold gaussianKernel; fun_prop)]
  exact (hint.congr fun t _ x => heq t x).congr_weight heq

/-- **The reciprocal of the reference density stays in the class.** -/
theorem tempered_inv_referenceDensity (hd : 0 < d) :
    Tempered (fun t (x : Euc d) => (referenceDensity d t x)⁻¹)
      (fun t (x : Euc d) => (referenceDensity d t x)⁻¹) :=
  Tempered.inv (fun _ ht x => referenceDensity_pos hd ht x) (tempered_referenceDensity hd)

/-- The unnormalized posterior first moment, bounded by the density. -/
theorem tempered_referenceNumerator (hd : 0 < d) :
    Tempered (fun t (x : Euc d) => referenceDensity d t x)
      (fun t (x : Euc d) => ∫ y, gaussianKernel d t (x - y) • y ∂(Cloud.Revised.reference d)) := by
  have hprob : IsProbabilityMeasure (Cloud.Revised.wordLaw d) := Cloud.Revised.isProbabilityMeasure_wordLaw hd
  have hcont : ∀ (t : ℝ) (x : Euc d),
      Continuous fun y : Cloud.Revised.Word d => gaussianKernel d t (x - (y : Euc d)) • (y : Euc d) := by
    intro t x
    exact (continuous_kernel_word d t x).smul continuous_subtype_val
  have hint : Tempered
      (fun t (x : Euc d) => ∫ y, gaussianKernel d t (x - (y : Euc d)) ∂(Cloud.Revised.wordLaw d))
      (fun t (x : Euc d) =>
        ∫ y, gaussianKernel d t (x - (y : Euc d)) • (y : Euc d) ∂(Cloud.Revised.wordLaw d)) := by
    refine tempered_integral (μ := Cloud.Revised.wordLaw d)
      (fun x y => (contDiffOn_gaussianKernel_time d (x - (y : Euc d))).smul contDiffOn_const)
      (fun s _ x => (hcont s x).stronglyMeasurable)
      (fun t ht x y => (gaussianKernel_pos ht _).le)
      (fun t _ x => (continuous_kernel_word d t x).stronglyMeasurable) ?_ ?_
    · intro t₁ t₂ ht₁ x
      exact ⟨(2 * Real.pi * t₁) ^ (-(d : ℝ) / 2), fun t ht y =>
        gaussianKernel_le_const ht₁ ht _⟩
    · intro t₁ t₂ ht₁ k
      obtain ⟨C, b, hC, hb, hbd⟩ := tempered_kernel_word_bound d t₁ t₂ ht₁ k
      refine ⟨C * (Real.sqrt d), b, by positivity, hb, fun t ht x y => ?_⟩
      have ht0 : 0 < t := lt_of_lt_of_le ht₁ ht.1
      have hcd : ContDiffAt ℝ (k : WithTop ℕ∞)
          (fun s => gaussianKernel d s (x - (y : Euc d))) t :=
        ((contDiffOn_gaussianKernel_time d (x - (y : Euc d))).contDiffAt
          (Ioi_mem_nhds ht0)).of_le (by simp)
      rw [iteratedDeriv_smul_const hcd, norm_smul]
      have h1 := hbd t ht x y
      have h2 := Cloud.Revised.norm_word y
      have hk : (0 : ℝ) ≤ gaussianKernel d t (x - (y : Euc d)) := (gaussianKernel_pos ht0 _).le
      calc ‖iteratedDeriv k (fun s => gaussianKernel d s (x - (y : Euc d))) t‖ *
            ‖(y : Euc d)‖
          ≤ (C * Real.exp (b * ‖x‖) * gaussianKernel d t (x - (y : Euc d))) *
              (Real.sqrt d) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C * (Real.sqrt d) * Real.exp (b * ‖x‖) *
              gaussianKernel d t (x - (y : Euc d)) := by ring
  have heqW : ∀ (t : ℝ) (x : Euc d),
      ∫ y, gaussianKernel d t (x - (y : Euc d)) ∂(Cloud.Revised.wordLaw d) = referenceDensity d t x := by
    intro t x
    rw [referenceDensity, smoothedDensity,
      integral_reference_eq_wordLaw d (fun y => gaussianKernel d t (x - y))
        (by unfold gaussianKernel; fun_prop)]
  have heqF : ∀ (t : ℝ) (x : Euc d),
      ∫ y, gaussianKernel d t (x - (y : Euc d)) • (y : Euc d) ∂(Cloud.Revised.wordLaw d)
        = ∫ y, gaussianKernel d t (x - y) • y ∂(Cloud.Revised.reference d) := by
    intro t x
    rw [integral_reference_eq_wordLaw d (fun y => gaussianKernel d t (x - y) • y)
      (by unfold gaussianKernel; fun_prop)]
  exact (hint.congr fun t _ x => heqF t x).congr_weight heqW

/-- **The reference posterior mean is bounded, with all its derivatives.** -/
theorem tempered_referenceMean (hd : 0 < d) :
    Tempered (fun _ (_ : Euc d) => (1 : ℝ)) (fun t (x : Euc d) => referenceMean d t x) := by
  have hprob : IsProbabilityMeasure (Cloud.Revised.reference d) := Cloud.Revised.isProbabilityMeasure_reference hd
  have h := (tempered_inv_referenceDensity hd).smul (tempered_referenceNumerator hd)
  refine (h.congr ?_).mono ?_
  · intro t ht x
    exact (posteriorMean_eq_weighted_integral (Cloud.Revised.reference d) (Cloud.Revised.memLp_reference (show 1 ≤ d from hd)) ht x).symm
  · intro t ht x
    rw [inv_mul_cancel₀ (referenceDensity_pos hd ht x).ne']

end
end DiffusionLower.Dense.Revised
