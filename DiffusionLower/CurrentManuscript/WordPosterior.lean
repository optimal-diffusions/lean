import DiffusionLower.CurrentManuscript.PointwiseOracle
import DiffusionLower.CurrentManuscript.PosteriorBias
import DiffusionLower.CurrentManuscript.LikelihoodTransfer

/-! Bridge the actual ball-valued iid words to the actual Gaussian posterior,
using noise-standard-deviation units throughout. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised SquareRoot.ImportanceCutoff Cloud.Revised

theorem integral_wordPosterior_eq {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (g : Euc m → B) (hg : Measurable g) :
    (∫ y : SquareRoot.Revised.Word m, g y ∂wordPosterior m t x) = ∫ y, g y ∂posterior m t x := by
  have h := integral_map (μ := wordPosterior m t x)
    (φ := (Subtype.val : SquareRoot.Revised.Word m → Euc m)) (by fun_prop) hg.aestronglyMeasurable
  rw [map_wordPosterior hm ht x, physicalPosterior_eq_posterior ht] at h
  exact h.symm

theorem noiseCenteredAverage_eq_weighted {m N : ℕ} (hm : 1 ≤ m)
    (S : Cloud m N) (t : ℝ) (x : Euc m) :
    noiseCenteredAverage S t x = weightedAverage (wordLikelihood m t x)
      (fun y : SquareRoot.Revised.Word m => normalizedPosteriorFluctuation m t x y) N S := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmS : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  simp only [noiseCenteredAverage, centeredAverage, weightedAverage, centeredTest,
    normalizedPosteriorFluctuation, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  field_simp [hmS]

theorem norm_word_normalizedFluctuation_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (_ht : 0 < t) (x : Euc m) (y : SquareRoot.Revised.Word m) :
    ‖normalizedPosteriorFluctuation m t x y‖ ≤ 2 * Real.sqrt m / Real.sqrt t := by
  have hy := norm_word y
  have ha : ‖referenceMean m t x‖ ≤ Real.sqrt m := by
    let := isProbabilityMeasure_reference (show 0 < m by omega)
    exact Dense.PhysicalChannel.norm_posteriorMean_le _ t x (ae_norm_reference_le m)
  rw [normalizedPosteriorFluctuation, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t))]
  have h : ‖(y : Euc m) - referenceMean m t x‖ ≤ 2 * Real.sqrt m :=
    (norm_sub_le (y : Euc m) (referenceMean m t x)).trans (by linarith)
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg t))
  simpa only [div_eq_mul_inv, mul_comm] using hh

theorem truncated_word_mean_eq_posterior {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) {A : ℝ} (hA : 0 < A) :
    (∫ y : SquareRoot.Revised.Word m, truncatedWeightedVector (wordLikelihood m t x)
      (fun y : SquareRoot.Revised.Word m => normalizedPosteriorFluctuation m t x y) A y ∂wordLaw m) =
    ∫ y in {y | information m t x y ≤ Real.log A}, normalizedPosteriorFluctuation m t x y
      ∂posterior m t x := by
  rw [truncated_mean_change_measure (wordLaw m) (wordLikelihood m t x)
    (fun y : SquareRoot.Revised.Word m => normalizedPosteriorFluctuation m t x y)
    (measurable_wordLikelihood m t x) (fun y => (wordLikelihood_pos hm ht x y).le) A]
  rw [← integral_indicator (measurableSet_le (measurable_wordLikelihood m t x) measurable_const)]
  have hi : Measurable (information m t x) :=
    ((continuous_likelihood m t x).log (fun y => (likelihood_pos hm ht x y).ne')).measurable
  let g := {y | information m t x y ≤ Real.log A}.indicator (normalizedPosteriorFluctuation m t x)
  have hnormMeas : Measurable (normalizedPosteriorFluctuation m t x) := by
    unfold normalizedPosteriorFluctuation
    fun_prop
  have hg : Measurable g := hnormMeas.indicator (measurableSet_le hi measurable_const)
  have hmap := integral_wordPosterior_eq hm ht x g hg
  rw [integral_indicator (measurableSet_le hi measurable_const)] at hmap
  rw [← hmap]
  apply integral_congr_ae
  filter_upwards with y
  have he := Real.log_le_log_iff (wordLikelihood_pos hm ht x y) hA
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, g, information, wordLikelihood] at he ⊢
  simp only [he]

end DiffusionLower.CurrentManuscript
