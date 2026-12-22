import DiffusionLower.CurrentManuscript.WordPosterior

/-! Actual codebook probability of a differing reply, transferred to
posterior exponential kernels. This concerns the current all-positive-time
pointwise oracle, not the older energy/time-mask oracle.
-/

noncomputable section
open MeasureTheory

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised SquareRoot.ImportanceCutoff Cloud.Revised

theorem pointwiseOracle_probability_kernel {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    {t esc A : ℝ} (ht : 0 < t) (he : 0 < esc) (hA : 0 < A) (x : Euc m)
    (hmean : ‖∫ y in {y | information m t x y ≤ Real.log A},
      normalizedPosteriorFluctuation m t x y ∂posterior m t x‖ ≤ esc / Real.sqrt 2 / 2) :
    (cloudLaw m N).real {S | pointwiseOracle S esc t x ≠ referenceField m t x} ≤
      ((N : ℝ) / A) *
        (∫ y, Real.exp (-|information m t x y - Real.log A|) ∂posterior m t x) +
      (8 * A / ((N : ℝ) * esc ^ 2)) *
        ∫ y, Real.exp (-|information m t x y - Real.log A|) *
          ‖normalizedPosteriorFluctuation m t x y‖ ^ 2 ∂posterior m t x := by
  let := isProbabilityMeasure_wordLaw (show 0 < m by omega)
  let := isProbabilityMeasure_cloudLaw (N := N) hm
  let W := wordLikelihood m t x
  let f := fun y : SquareRoot.Revised.Word m => normalizedPosteriorFluctuation m t x y
  let K := fun y : Euc m => Real.exp (-|information m t x y - Real.log A|)
  let C := 2 * Real.sqrt m / Real.sqrt t
  have hf : Measurable f := by unfold f normalizedPosteriorFluctuation; fun_prop
  have hi : Measurable (information m t x) :=
    ((continuous_likelihood m t x).log (fun y => (likelihood_pos hm ht x y).ne')).measurable
  have hK : Measurable K := Real.continuous_exp.measurable.comp
    ((continuous_abs.measurable.comp (hi.sub_const (Real.log A))).neg)
  have hnorm : Measurable (fun y : Euc m => ‖normalizedPosteriorFluctuation m t x y‖ ^ 2) := by
    unfold normalizedPosteriorFluctuation
    fun_prop
  have hmean' : ‖∫ y, truncatedWeightedVector W f A y ∂wordLaw m‖ ≤ esc / Real.sqrt 2 / 2 := by
    rw [truncated_word_mean_eq_posterior hm ht x hA]
    exact hmean
  have hp := likelihood_average_probability_kernel (wordLaw m) W f
    (measurable_wordLikelihood m t x) (wordLikelihood_pos hm ht x)
    (integrable_wordLikelihood hm ht x) (integral_wordLikelihood hm ht x) hf
    C (by positivity) (norm_word_normalizedFluctuation_le hm ht x) hA
    (by positivity : 0 < esc / Real.sqrt 2) hN hmean'
  have hsub : {S : Cloud m N | pointwiseOracle S esc t x ≠ referenceField m t x} ⊆
      {S | esc / Real.sqrt 2 < ‖weightedAverage W f N S‖} := by
    intro S hS
    change esc / Real.sqrt 2 < ‖weightedAverage (wordLikelihood m t x)
      (fun y : SquareRoot.Revised.Word m => normalizedPosteriorFluctuation m t x y) N S‖
    rw [← noiseCenteredAverage_eq_weighted hm S t x]
    exact pointwiseOracle_diff_requires_average hm hN S ht he x hS
  have hmap := integral_wordPosterior_eq hm ht x K hK
  have hmapw := integral_wordPosterior_eq hm ht x
    (fun y => K y * ‖normalizedPosteriorFluctuation m t x y‖ ^ 2) (hK.mul hnorm)
  have hcoeff : 4 * A / ((N : ℝ) * (esc / Real.sqrt 2) ^ 2) =
      8 * A / ((N : ℝ) * esc ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hp' : (cloudLaw m N).real {S | esc / Real.sqrt 2 < ‖weightedAverage W f N S‖} ≤
      ((N : ℝ) / A) * (∫ y, K y ∂posterior m t x) +
      (8 * A / ((N : ℝ) * esc ^ 2)) *
        ∫ y, K y * ‖normalizedPosteriorFluctuation m t x y‖ ^ 2 ∂posterior m t x := by
    rw [← hmap, ← hmapw]
    simpa only [hcoeff, W, f, K, information, wordLikelihood, wordPosterior,
      iidLaw, cloudLaw, Cloud.Revised.wordsLaw] using hp
  exact (measureReal_mono hsub).trans hp'

/-- The bias premise above is discharged by the actual posterior covariance
and information concentration when the cutoff is outside the window. -/
theorem pointwiseOracle_probability_kernel_off_window {m N : ℕ}
    (hm : 1 ≤ m) (hN : 0 < N) {t esc A r : ℝ}
    (ht : 0 < t) (he : 0 < esc) (hA : 0 < A) (hr : 0 < r) (x : Euc m)
    (hout : r < |Real.log A - ∫ y, information m t x y ∂posterior m t x|)
    (hsmall : 2 * Real.exp (-(1 / 32) * min (r ^ 2 / (m : ℝ)) r) ≤ esc ^ 2 / 8) :
    (cloudLaw m N).real {S | pointwiseOracle S esc t x ≠ referenceField m t x} ≤
      ((N : ℝ) / A) *
        (∫ y, Real.exp (-|information m t x y - Real.log A|) ∂posterior m t x) +
      (8 * A / ((N : ℝ) * esc ^ 2)) *
        ∫ y, Real.exp (-|information m t x y - Real.log A|) *
          ‖normalizedPosteriorFluctuation m t x y‖ ^ 2 ∂posterior m t x := by
  apply pointwiseOracle_probability_kernel hm hN ht he hA x
  have hb := (posterior_truncation_bias_off_window hm ht hr x (Real.log A) hout).trans hsmall
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ esc / Real.sqrt 2 / 2)).mp
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  convert hb using 1
  ring

end DiffusionLower.CurrentManuscript
