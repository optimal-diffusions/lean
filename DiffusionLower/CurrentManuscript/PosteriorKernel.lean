import DiffusionLower.CurrentManuscript.DyadicKernelIntegral
import DiffusionLower.Cloud.RevisedInformation
import DiffusionLower.CurrentManuscript.PosteriorMoments
import DiffusionLower.CurrentManuscript.TailMoment

/-! Actual conditioned-Gaussian posterior specialization of the kernel sum
in the current Appendix O. This uses the proved posterior law and its genuine
information-density tail, with no supplied tail or integral certificate.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace DiffusionLower.CurrentManuscript
open Cloud.Revised

theorem posterior_dyadic_kernel_sum {m N : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < t) (x : Euc m) (s : Finset ℕ)
    (hs : s ⊆ Finset.range N) (b w : ℝ) (hw : 0 < w) (hb : |b| ≤ w / 4)
    (hout : ∀ j ∈ s, w < |j * Real.log 2 -
      ∫ y, information m t x y ∂posterior m t x|) :
    (∑ j ∈ s, ∫ y, Real.exp (-|information m t x y - (b + j * Real.log 2)|)
      ∂posterior m t x) ≤
      8 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (m : ℝ)) (w / 2)) +
        4 * Real.exp (-w / 4) := by
  let := isProbabilityMeasure_posterior ht hm x
  have hi : Measurable (information m t x) :=
    ((continuous_likelihood m t x).log (fun y => (likelihood_pos hm ht x y).ne')).measurable
  have hsum := integrated_dyadic_kernel_probability (posterior m t x) s hs
    (information m t x) hi b (∫ y, information m t x y ∂posterior m t x)
    w hw.le hb hout
  have htail := posterior_information_tail hm ht (by positivity : 0 < w / 2) x
  simp only [centeredInformation] at htail
  have h := add_le_add_right (mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 4))
    (4 * Real.exp (-w / 4))
  exact hsum.trans (by convert h using 1 <;> ring)

/-- The weighted size sum uses actual posterior fourth moments, and still
has no factor for the number of candidate codebook sizes. -/
theorem posterior_weighted_dyadic_kernel_sum {m N : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < t) (x : Euc m) (s : Finset ℕ)
    (hs : s ⊆ Finset.range N) (b w : ℝ) (hw : 0 < w) (hb : |b| ≤ w / 4)
    (hout : ∀ j ∈ s, w < |j * Real.log 2 -
      ∫ y, information m t x y ∂posterior m t x|) :
    (∑ j ∈ s, ∫ y, Real.exp (-|information m t x y - (b + j * Real.log 2)|) *
      ‖normalizedPosteriorFluctuation m t x y‖ ^ 2 ∂posterior m t x) ≤
      4 * Real.sqrt ((m : ℝ) ^ 2 + 4 * m) *
        Real.sqrt (2 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (m : ℝ)) (w / 2))) +
      4 * Real.exp (-w / 4) * m := by
  let := isProbabilityMeasure_posterior ht hm x
  let μ := posterior m t x
  let F := fun y => ‖normalizedPosteriorFluctuation m t x y‖ ^ 2
  let I := ∫ y, information m t x y ∂μ
  let E : Set (Euc m) := {y | w / 2 < |information m t x y - I|}
  have hi : Measurable (information m t x) :=
    ((continuous_likelihood m t x).log (fun y => (likelihood_pos hm ht x y).ne')).measurable
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hi.sub_const I))
  have hF := normalizedPosteriorFluctuation_normSq_memLp hm ht x
  have hsum := integrated_dyadic_kernel_localization μ s hs (information m t x) F
    hi (hF.integrable (by norm_num)) (fun _ => sq_nonneg _) b I w hw.le hb hout
  have hmoment := setIntegral_le_sqrt_second_moment hF (fun _ => sq_nonneg _) hE
  have hfour : (∫ y, F y ^ 2 ∂μ) ≤ (m : ℝ) ^ 2 + 4 * m := by
    simpa only [F, μ, ← pow_mul] using normalizedPosteriorFluctuation_fourth hm ht x
  have htail := posterior_information_tail hm ht (by positivity : 0 < w / 2) x
  simp only [centeredInformation] at htail
  have hmoment' : (∫ y in E, F y ∂μ) ≤
      Real.sqrt ((m : ℝ) ^ 2 + 4 * m) *
        Real.sqrt (2 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (m : ℝ)) (w / 2))) := by
    apply hmoment.trans
    exact mul_le_mul (Real.sqrt_le_sqrt hfour) (Real.sqrt_le_sqrt htail)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsecond := normalizedPosteriorFluctuation_second hm ht x
  apply hsum.trans
  change 4 * (∫ y in E, F y ∂μ) + 4 * Real.exp (-w / 4) * (∫ y, F y ∂μ) ≤ _
  calc
    _ ≤ 4 * (Real.sqrt ((m : ℝ) ^ 2 + 4 * m) *
        Real.sqrt (2 * Real.exp (-(1 / 32) * min ((w / 2) ^ 2 / (m : ℝ)) (w / 2)))) +
        4 * Real.exp (-w / 4) * m := by
      exact add_le_add (mul_le_mul_of_nonneg_left hmoment' (by norm_num))
        (mul_le_mul_of_nonneg_left hsecond (by positivity))
    _ = _ := by ring

end DiffusionLower.CurrentManuscript
