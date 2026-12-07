import DiffusionLower.SquareRoot.RevisedOracle
import DiffusionLower.SquareRoot.ImportanceCutoff
import DiffusionLower.Cloud.RevisedInformation

/-! # Actual likelihood-weighted posterior estimates of a cloud -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.SquareRoot.Revised
noncomputable section

def wordLikelihood (m : ℕ) (t : ℝ) (x : Euc m) (y : Word m) : ℝ :=
  DiffusionLower.Cloud.Revised.likelihood m t x y

def wordPosterior (m : ℕ) (t : ℝ) (x : Euc m) : Measure (Word m) :=
  ImportanceCutoff.weightedLaw (DiffusionLower.Cloud.Revised.wordLaw m) (wordLikelihood m t x)

def centeredTest (m : ℕ) (t : ℝ) (x : Euc m) (y : Word m) : Euc m :=
  (2*Real.sqrt m)⁻¹ • ((y : Euc m)-referenceMean m t x)

def centeredAverage {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) : Euc m :=
  ImportanceCutoff.weightedAverage (wordLikelihood m t x) (centeredTest m t x) N S

theorem measurable_wordLikelihood (m : ℕ) (t : ℝ) (x : Euc m) :
    Measurable (wordLikelihood m t x) :=
  (DiffusionLower.Cloud.Revised.continuous_likelihood m t x).measurable.comp (by fun_prop)

theorem wordLikelihood_pos {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) (y : Word m) : 0 < wordLikelihood m t x y :=
  DiffusionLower.Cloud.Revised.likelihood_pos hm ht x y

theorem integrable_wordLikelihood {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) : Integrable (wordLikelihood m t x) (DiffusionLower.Cloud.Revised.wordLaw m) := by
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  have hi : Integrable (DiffusionLower.Cloud.Revised.likelihood m t x)
      (DiffusionLower.Cloud.Revised.reference m) :=
    (Dense.PhysicalChannel.integrable_gaussianKernel _ ht x).div_const _
  rw [← DiffusionLower.Cloud.Revised.map_wordLaw m] at hi
  exact (integrable_map_measure
    (DiffusionLower.Cloud.Revised.continuous_likelihood m t x).aestronglyMeasurable (by fun_prop)).mp hi

theorem integral_wordLikelihood {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) : ∫ y, wordLikelihood m t x y ∂DiffusionLower.Cloud.Revised.wordLaw m = 1 := by
  have hi := integral_map (μ := DiffusionLower.Cloud.Revised.wordLaw m)
    (φ := (Subtype.val : Word m → Euc m)) (by fun_prop)
    (DiffusionLower.Cloud.Revised.continuous_likelihood m t x).aestronglyMeasurable
  rw [DiffusionLower.Cloud.Revised.map_wordLaw] at hi
  exact hi.symm.trans (DiffusionLower.Cloud.Revised.integral_likelihood hm ht x)

/-- Forgetting the ball-subtype representation gives the actual physical posterior. -/
theorem map_wordPosterior {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    (wordPosterior m t x).map (Subtype.val : Word m → Euc m) =
      Dense.PhysicalChannel.posterior (DiffusionLower.Cloud.Revised.reference m) t x := by
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  ext s hs
  have hbridge := setLIntegral_map (μ := DiffusionLower.Cloud.Revised.wordLaw m)
    (g := (Subtype.val : Word m → Euc m)) hs
    (DiffusionLower.Cloud.Revised.continuous_likelihood m t x).measurable.ennreal_ofReal (by fun_prop)
  rw [DiffusionLower.Cloud.Revised.map_wordLaw] at hbridge
  rw [Measure.map_apply (by fun_prop) hs, wordPosterior, ImportanceCutoff.weightedLaw,
    withDensity_apply _ ((show Measurable (Subtype.val : Word m → Euc m) from by fun_prop) hs),
    Dense.PhysicalChannel.posterior_eq_withDensity _ ht x, withDensity_apply _ hs]
  exact hbridge.symm

theorem isProbabilityMeasure_wordPosterior {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) : IsProbabilityMeasure (wordPosterior m t x) :=
  ImportanceCutoff.weightedLaw_isProbabilityMeasure _ (integrable_wordLikelihood hm ht x)
    (fun y => (wordLikelihood_pos hm ht x y).le) (integral_wordLikelihood hm ht x)

theorem measurable_centeredTest (m : ℕ) (t : ℝ) (x : Euc m) :
    Measurable (centeredTest m t x) := by
  unfold centeredTest
  fun_prop

theorem norm_centeredTest_le {m : ℕ} (hm : 1 ≤ m) (t : ℝ) (x : Euc m) (y : Word m) :
    ‖centeredTest m t x y‖ ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hs : 0 < 2*Real.sqrt m := by positivity
  rw [centeredTest, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
    inv_mul_le_iff₀ hs]
  have hy := DiffusionLower.Cloud.Revised.norm_word y
  have ha : ‖referenceMean m t x‖ ≤ Real.sqrt m := by
    let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
    exact Dense.PhysicalChannel.norm_posteriorMean_le _ t x (DiffusionLower.Cloud.Revised.ae_norm_reference_le m)
  exact (norm_sub_le _ _).trans (by change ‖(y : Euc m)‖ + ‖referenceMean m t x‖ ≤ _; linarith)

theorem integral_centeredTest {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    ∫ y, centeredTest m t x y ∂wordPosterior m t x = 0 := by
  have hmap := integral_map (μ := wordPosterior m t x)
    (φ := (Subtype.val : Word m → Euc m)) (by fun_prop)
    (f := fun y : Euc m => (2*Real.sqrt m)⁻¹ • (y-referenceMean m t x)) (by fun_prop)
  rw [map_wordPosterior hm ht x, integral_smul] at hmap
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let p := Dense.PhysicalChannel.posterior (DiffusionLower.Cloud.Revised.reference m) t x
  let := Dense.PhysicalChannel.isProbabilityMeasure_posterior (DiffusionLower.Cloud.Revised.reference m) t x
  have hi : Integrable id p := by
    apply (MemLp.of_bound (p := 2) (by fun_prop) (Real.sqrt m)
      ((Dense.PhysicalChannel.posterior_absolutelyContinuous _ t x).ae_le
        (DiffusionLower.Cloud.Revised.ae_norm_reference_le m))).integrable
    norm_num
  have hE : ∫ y, (y-referenceMean m t x) ∂p = 0 := by
    change (∫ y, id y - referenceMean m t x ∂p) = 0
    rw [integral_sub hi (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact sub_self _
  rw [hE,smul_zero] at hmap
  exact hmap.symm

theorem likelihoodRatio_eq_average {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) :
    likelihoodRatio S t x = ImportanceCutoff.likelihoodAverage (wordLikelihood m t x) N S := by
  rw [likelihoodRatio, smoothedDensity_empiricalPrior]
  simp only [ImportanceCutoff.likelihoodAverage, wordLikelihood, DiffusionLower.Cloud.Revised.likelihood, referenceDensity]
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem norm_centeredAverage_le {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) : ‖centeredAverage S t x‖ ≤ likelihoodRatio S t x := by
  rw [likelihoodRatio_eq_average, centeredAverage, ImportanceCutoff.weightedAverage,
    ImportanceCutoff.likelihoodAverage, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg N))
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wordLikelihood_pos hm ht x (S j))]
  exact mul_le_of_le_one_right (wordLikelihood_pos hm ht x (S j)).le
    (norm_centeredTest_le hm t x (S j))

/-- The normalized empirical correction is the actual centered importance estimate. -/
theorem centeredAverage_identity {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    (2*Real.sqrt m) • centeredAverage S t x =
      likelihoodRatio S t x • (empiricalMean S t x-referenceMean m t x) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hC : 2*Real.sqrt m ≠ 0 := by positivity
  have hp := (empiricalDensity_pos hN S ht x).ne'
  have hg := (DiffusionLower.Cloud.Revised.referenceDensity_pos hm ht x).ne'
  have hleft : (2*Real.sqrt m) • centeredAverage S t x =
      ∑ j : Fin N, ((N : ℝ)⁻¹ * (gaussianKernel m t (x-(S j : Euc m)) /
        referenceDensity m t x)) • ((S j : Euc m)-referenceMean m t x) := by
    unfold centeredAverage ImportanceCutoff.weightedAverage centeredTest wordLikelihood
      DiffusionLower.Cloud.Revised.likelihood
    simp only [Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [referenceDensity]
    field_simp
  rw [hleft]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hcoef : (∑ j : Fin N, (N : ℝ)⁻¹ * (gaussianKernel m t (x-(S j : Euc m)) /
      referenceDensity m t x)) = likelihoodRatio S t x := by
    rw [likelihoodRatio_eq_average]
    simp only [ImportanceCutoff.likelihoodAverage, wordLikelihood, DiffusionLower.Cloud.Revised.likelihood,
      Finset.mul_sum, referenceDensity]
  have hnum : (∑ j : Fin N, ((N : ℝ)⁻¹ *
      (gaussianKernel m t (x-(S j : Euc m))/referenceDensity m t x)) • (S j : Euc m)) =
        (referenceDensity m t x)⁻¹ • empiricalNumerator S t x := by
    unfold empiricalNumerator
    simp only [Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  rw [hcoef, hnum]
  congr 1
  rw [empiricalMean, smul_smul]
  congr 1
  unfold likelihoodRatio
  field_simp

/-- Exact oracle correction, in the bounded centered empirical coordinates. -/
theorem scoreDifference_eq_centeredAverage {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    scoreDifference S t x = (2*Real.sqrt m/(t*likelihoodRatio S t x)) •
      centeredAverage S t x := by
  have hF := (likelihoodRatio_pos hm hN S ht x).ne'
  have h := congrArg (fun y : Euc m => (likelihoodRatio S t x)⁻¹ • y)
    (centeredAverage_identity hm hN S ht x)
  simp only [smul_smul, inv_mul_cancel₀ hF, one_smul] at h
  rw [scoreDifference, ← h, smul_smul]
  congr 1
  field_simp

/-- The source's actual energy identity; no empirical approximation is assumed. -/
theorem energy_eq_centeredAverage {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    energy S t x = (4*m/t) * (‖centeredAverage S t x‖^2/likelihoodRatio S t x) := by
  have hF := (likelihoodRatio_pos hm hN S ht x).ne'
  rw [energy, scoreDifference_eq_centeredAverage hm hN S ht x, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  field_simp
  ring

/-- Revelation requires both a substantial empirical likelihood and a
substantial centered empirical correction. -/
theorem revealing_requires_averages {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {esc t : ℝ} (_hesc : 0 < esc)
    (x : Euc m) (hrev : (t,x) ∈ revealingSet S esc) :
    esc^2*t/(16*m) < likelihoodRatio S t x ∧
      esc^2*t/(16*m) < ‖centeredAverage S t x‖ := by
  have ht : 0 < t := by have := hrev.1; linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hF := likelihoodRatio_pos hm hN S ht x
  have hU := norm_centeredAverage_le hm S ht x
  have hH := hrev.2
  rw [energy_eq_centeredAverage hm hN S ht x] at hH
  have hquot : ‖centeredAverage S t x‖^2/likelihoodRatio S t x ≤ ‖centeredAverage S t x‖ := by
    apply (div_le_iff₀ hF).mpr
    nlinarith [norm_nonneg (centeredAverage S t x)]
  have hb : esc^2*t/(16*m) < ‖centeredAverage S t x‖^2/likelihoodRatio S t x := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 16*m)).mpr
    have hmul := (lt_div_iff₀ ht).mp (show esc^2/4 <
      (4*m*(‖centeredAverage S t x‖^2/likelihoodRatio S t x))/t by
        simpa only [div_mul_eq_mul_div] using hH)
    nlinarith
  exact ⟨(hb.trans_le hquot).trans_le hU, hb.trans_le hquot⟩

end
end DiffusionLower.SquareRoot.Revised
