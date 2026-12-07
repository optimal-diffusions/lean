import DiffusionLower.Dense.RevisedOracleEnergy
import DiffusionLower.Dense.IndependentSums

/-!
# Revised dense independent-word loss decomposition

Geometric multiplicities use M. The posterior and directional norms live in
the distinct ambient dimension d; the proof uses the actual revised word law.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense (cloudSize cloudSize_pos omega cutoff cutoff_le_one cutoff_nonneg
  cutoff_of_le_one cutoff_of_two_le contDiff_cutoff bounded_vector_memLp_two
  independent_centered_sum_energy_le independent_sum_energy_eq_centered_add_bias
  removedFraction suppression_sum_le)

def referenceLikelihood (d : ℕ) (t : ℝ) (x y : Euc d) : ℝ :=
  gaussianKernel d t (x - y) / referenceDensity d t x

/-- One suppressed contribution from a word in cloud `i`. -/
def wordContribution {d M : ℕ} (K t : ℝ) (x : Euc d) (i : Fin M) (y : Cloud.Revised.Word d) : Euc d :=
  let w := referenceLikelihood d t x y / (cloudSize M i : ℝ)
  (w * (1 - cutoff (w / K))) • ((y : Euc d) - referenceMean d t x)

/-- The actual mean of the removed numerator over the independent books. -/
def removedNumeratorMean (d M : ℕ) (K t : ℝ) (x : Euc d) : Euc d :=
  ∫ C : Book d M, removedNumerator C K t x ∂bookLaw d M

theorem referenceLikelihood_pos {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (x y : Euc d) : 0 < referenceLikelihood d t x y :=
  div_pos (gaussianKernel_pos ht _) (referenceDensity_pos hd ht x)

theorem measurable_referenceLikelihood (d : ℕ) (t : ℝ) (x : Euc d) :
    Measurable (referenceLikelihood d t x) := by
  unfold referenceLikelihood gaussianKernel
  fun_prop

theorem integrable_referenceLikelihood {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (x : Euc d) : Integrable (referenceLikelihood d t x) (Cloud.Revised.reference d) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  exact (PhysicalChannel.integrable_gaussianKernel (Cloud.Revised.reference d) ht x).div_const _

theorem referenceLikelihood_le {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (x y : Euc d) : referenceLikelihood d t x y ≤
      PhysicalChannel.densityConstant d t / referenceDensity d t x := by
  apply div_le_div_of_nonneg_right ?_ (referenceDensity_pos hd ht x).le
  rw [PhysicalChannel.gaussianKernel_eq_quadratic ht]
  exact mul_le_of_le_one_right (PhysicalChannel.densityConstant_pos ht).le
    (SqrtDiffusion.Channel.quadraticWeight_le_one _ _ _)

theorem posterior_residual_integral_eq_zero {d : ℕ} (hd : 0 < d)
    (t : ℝ) (x : Euc d) :
    (∫ y : Euc d, y - referenceMean d t x
      ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x) = 0 := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.Revised.reference d) t x
  have hb := (PhysicalChannel.posterior_absolutelyContinuous (Cloud.Revised.reference d) t x).ae_le
    (Cloud.Revised.ae_norm_reference_le d)
  have hi : Integrable id (PhysicalChannel.posterior (Cloud.Revised.reference d) t x) :=
    (MemLp.of_bound (p := 2) (by fun_prop) _ hb).integrable (by norm_num)
  change (∫ y : Euc d, id y - referenceMean d t x
    ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x) = 0
  rw [integral_sub hi (integrable_const _), integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  exact sub_self _

theorem measurable_wordContribution {d M : ℕ} (K t : ℝ)
    (x : Euc d) (i : Fin M) : Measurable (wordContribution K t x i) := by
  unfold wordContribution
  exact (((measurable_referenceLikelihood d t x).comp (by fun_prop)).div_const _ |>.mul
    (measurable_const.sub (contDiff_cutoff.continuous.measurable.comp
      ((((measurable_referenceLikelihood d t x).comp (by fun_prop)).div_const _).div_const K)))).smul
    (measurable_subtype_coe.sub measurable_const)

theorem norm_wordContribution_le {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc d) (i : Fin M) (y : Cloud.Revised.Word d) :
    ‖wordContribution K t x i y‖ ≤ (2 * K) * (2 * Real.sqrt d) := by
  let w := referenceLikelihood d t x y / (cloudSize M i : ℝ)
  have hw : 0 ≤ w := div_nonneg (referenceLikelihood_pos hd ht x y).le (Nat.cast_nonneg _)
  have hR : ‖(y : Euc d) - referenceMean d t x‖ ≤ 2 * Real.sqrt d := by
    apply (norm_sub_le _ _).trans
    linarith [Cloud.Revised.norm_word y, norm_referenceMean_le hd t x]
  change ‖(w * (1 - cutoff (w / K))) • ((y : Euc d) - referenceMean d t x)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (suppression_nonneg hw)]
  exact mul_le_mul (suppression_le_two_mul hw hK) hR (norm_nonneg _) (by positivity)

theorem removedNumerator_eq_sum_wordContribution {d M : ℕ} (C : Book d M)
    (K t : ℝ) (x : Euc d) :
    removedNumerator C K t x = ∑ ij : WordIndex M, wordContribution K t x ij.1 (C ij) := by
  unfold removedNumerator
  apply Finset.sum_congr rfl
  intro ij _
  have he : referenceLikelihood d t x (C ij) / (cloudSize M ij.1 : ℝ) =
      likelihoodWeight C t x ij := by unfold referenceLikelihood likelihoodWeight; ring
  simp only [wordContribution, he, posteriorResidual]


theorem wordContribution_memLp_two {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc d) (i : Fin M) :
    MemLp (wordContribution K t x i) 2 (Cloud.Revised.wordLaw d) := by
  let _ := Cloud.Revised.isProbabilityMeasure_wordLaw hd
  exact bounded_vector_memLp_two (Cloud.Revised.wordLaw d) (measurable_wordContribution K t x i)
    ((2 * K) * (2 * Real.sqrt d)) (norm_wordContribution_le hd hK ht x i)

theorem removedNumeratorMean_eq_sum {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    removedNumeratorMean d M K t x =
      ∑ ij : WordIndex M, ∫ y : Cloud.Revised.Word d, wordContribution K t x ij.1 y ∂Cloud.Revised.wordLaw d := by
  let _ := Cloud.Revised.isProbabilityMeasure_wordLaw hd
  unfold removedNumeratorMean bookLaw Cloud.Revised.wordsLaw
  simp_rw [removedNumerator_eq_sum_wordContribution]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro ij _
    exact integral_comp_eval (μ:=fun _ : WordIndex M => Cloud.Revised.wordLaw d)
      (i:=ij) (wordContribution_memLp_two hd hK ht x ij.1).aestronglyMeasurable
  · intro ij _
    exact ((wordContribution_memLp_two hd hK ht x ij.1).comp_measurePreserving
      (measurePreserving_eval (fun _ : WordIndex M => Cloud.Revised.wordLaw d) ij)).integrable (by norm_num)

private theorem centered_word_sum_eq {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc d) (C : Book d M) :
    (∑ ij : WordIndex M, (wordContribution K t x ij.1 (C ij) -
      ∫ y : Cloud.Revised.Word d, wordContribution K t x ij.1 y ∂Cloud.Revised.wordLaw d)) =
      removedNumerator C K t x - removedNumeratorMean d M K t x := by
  rw [Finset.sum_sub_distrib, removedNumeratorMean_eq_sum hd hK ht x,
    removedNumerator_eq_sum_wordContribution]

/-- Actual independent-sum fluctuation bound before changing to posterior coordinates. -/
theorem removedNumerator_centered_energy_le_word_energies {d M : ℕ} (hd : 0 < d)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    (∫ C : Book d M, ‖removedNumerator C K t x - removedNumeratorMean d M K t x‖ ^ 2
      ∂bookLaw d M) ≤
      ∑ ij : WordIndex M, ∫ y : Cloud.Revised.Word d, ‖wordContribution K t x ij.1 y‖ ^ 2 ∂Cloud.Revised.wordLaw d := by
  let _ := Cloud.Revised.isProbabilityMeasure_wordLaw hd
  have h := independent_centered_sum_energy_le (Cloud.Revised.wordLaw d)
    (F := fun ij : WordIndex M => wordContribution K t x ij.1)
    (fun ij => measurable_wordContribution K t x ij.1)
    (fun _ => (2 * K) * (2 * Real.sqrt d)) (fun ij => norm_wordContribution_le hd hK ht x ij.1)
  simpa only [centered_word_sum_eq hd hK ht x, bookLaw, Cloud.Revised.wordsLaw] using h

/-- Exact actual fluctuation/bias decomposition, with the actual book mean. -/
theorem removedNumerator_energy_eq_centered_add_bias {d M : ℕ} (hd : 0 < d)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    (∫ C : Book d M, ‖removedNumerator C K t x‖ ^ 2 ∂bookLaw d M) =
      (∫ C : Book d M, ‖removedNumerator C K t x - removedNumeratorMean d M K t x‖ ^ 2
        ∂bookLaw d M) + ‖removedNumeratorMean d M K t x‖ ^ 2 := by
  let _ := Cloud.Revised.isProbabilityMeasure_wordLaw hd
  have h := independent_sum_energy_eq_centered_add_bias (Cloud.Revised.wordLaw d)
    (F := fun ij : WordIndex M => wordContribution K t x ij.1)
    (fun ij => measurable_wordContribution K t x ij.1)
    (fun _ => (2 * K) * (2 * Real.sqrt d)) (fun ij => norm_wordContribution_le hd hK ht x ij.1)
  rw [← removedNumeratorMean_eq_sum hd hK ht x] at h
  simpa only [centered_word_sum_eq hd hK ht x, ← removedNumerator_eq_sum_wordContribution,
    bookLaw, Cloud.Revised.wordsLaw] using h

/-- Physical posterior integrability is exactly likelihood-weighted prior integrability. -/
theorem integrable_posterior_iff_referenceLikelihood {d : ℕ} (hd : 0 < d)
    {t : ℝ} (ht : 0 < t) (x : Euc d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Euc d → E) :
    Integrable f (PhysicalChannel.posterior (Cloud.Revised.reference d) t x) ↔
      Integrable (fun y => referenceLikelihood d t x y • f y) (Cloud.Revised.reference d) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  rw [PhysicalChannel.posterior_eq_withDensity _ ht x]
  change Integrable f ((Cloud.Revised.reference d).withDensity
      (fun y => ENNReal.ofReal (referenceLikelihood d t x y))) ↔ _
  have h := integrable_withDensity_iff_integrable_smul' (μ := Cloud.Revised.reference d)
    (measurable_referenceLikelihood d t x).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (g := f)
  simpa only [ENNReal.toReal_ofReal (referenceLikelihood_pos hd ht x _).le] using h

/-- Integrate a genuinely integrable function under the actual physical posterior. -/
theorem integral_posterior_eq_referenceLikelihood {d : ℕ} (hd : 0 < d)
    {t : ℝ} (ht : 0 < t) (x : Euc d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Euc d → E) (hf : Integrable f (PhysicalChannel.posterior (Cloud.Revised.reference d) t x)) :
    (∫ y, f y ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x) =
      ∫ y, referenceLikelihood d t x y • f y ∂Cloud.Revised.reference d := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have _hweighted := (integrable_posterior_iff_referenceLikelihood hd ht x f).mp hf
  rw [PhysicalChannel.posterior_eq_withDensity _ ht x,
    integral_withDensity_eq_integral_toReal_smul]
  · change (∫ y, (ENNReal.ofReal (referenceLikelihood d t x y)).toReal • f y
      ∂Cloud.Revised.reference d) = _
    simp_rw [ENNReal.toReal_ofReal (referenceLikelihood_pos hd ht x _).le]
  · exact (measurable_referenceLikelihood d t x).ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top


/-- A cloud's remaining scalar suppression fraction in the actual posterior. -/
def remainingFraction (d M : ℕ) (K t : ℝ) (x : Euc d) (i : Fin M) (y : Euc d) : ℝ :=
  1 - cutoff (referenceLikelihood d t x y / (K * (cloudSize M i : ℝ)))

theorem remainingFraction_nonneg (d M : ℕ) (K t : ℝ) (x : Euc d) (i : Fin M) (y : Euc d) :
    0 ≤ remainingFraction d M K t x i y := sub_nonneg.mpr (cutoff_le_one _)

theorem remainingFraction_le_one (d M : ℕ) (K t : ℝ) (x : Euc d) (i : Fin M) (y : Euc d) :
    remainingFraction d M K t x i y ≤ 1 := by
  unfold remainingFraction
  linarith [cutoff_nonneg (referenceLikelihood d t x y / (K * (cloudSize M i : ℝ)))]

theorem measurable_remainingFraction (d M : ℕ) (K t : ℝ) (x : Euc d) (i : Fin M) :
    Measurable (remainingFraction d M K t x i) :=
  measurable_const.sub (contDiff_cutoff.continuous.measurable.comp
    ((measurable_referenceLikelihood d t x).div_const _))

theorem ae_norm_posterior_residual_le {d : ℕ} (hd : 0 < d) (t : ℝ) (x : Euc d) :
    ∀ᵐ y ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x,
      ‖y - referenceMean d t x‖ ≤ 2 * Real.sqrt d := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have hb := (PhysicalChannel.posterior_absolutelyContinuous (Cloud.Revised.reference d) t x).ae_le
    (Cloud.Revised.ae_norm_reference_le d)
  filter_upwards [hb] with y hy
  apply (norm_sub_le _ _).trans
  linarith [norm_referenceMean_le hd t x]

theorem integrable_posterior_remaining_residual {d M : ℕ} (hd : 0 < d)
    (K t : ℝ) (x : Euc d) (i : Fin M) :
    Integrable (fun y => remainingFraction d M K t x i y • (y - referenceMean d t x))
      (PhysicalChannel.posterior (Cloud.Revised.reference d) t x) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.Revised.reference d) t x
  apply (MemLp.of_bound (p := 2)
    (((measurable_remainingFraction d M K t x i).smul (measurable_id.sub measurable_const)).aestronglyMeasurable)
    (2 * Real.sqrt d) ?_).integrable (by norm_num)
  filter_upwards [ae_norm_posterior_residual_le hd t x] with y hy
  change ‖remainingFraction d M K t x i y • (y - referenceMean d t x)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (remainingFraction_nonneg d M K t x i y)]
  exact (mul_le_mul_of_nonneg_right (remainingFraction_le_one d M K t x i y) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hy)

private theorem integral_word_restriction {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Euc d → E) (hf : Integrable f (Cloud.Revised.reference d)) :
    (∫ y : Cloud.Revised.Word d, f y ∂Cloud.Revised.wordLaw d) = ∫ y, f y ∂Cloud.Revised.reference d := by
  have h := integral_map
    (show AEMeasurable (Subtype.val : Cloud.Revised.Word d → Euc d) (Cloud.Revised.wordLaw d) from by fun_prop)
    (show AEStronglyMeasurable f ((Cloud.Revised.wordLaw d).map Subtype.val) from by
      rw [Cloud.Revised.map_wordLaw]
      exact hf.aestronglyMeasurable)
  rw [Cloud.Revised.map_wordLaw] at h
  exact h.symm

/-- Each word expectation converts to one posterior contribution with its actual `1/n_i`. -/
theorem integral_wordContribution_eq_posterior {d M : ℕ} (hd : 0 < d)
    {K t : ℝ} (ht : 0 < t) (x : Euc d) (i : Fin M) :
    (∫ y : Cloud.Revised.Word d, wordContribution K t x i y ∂Cloud.Revised.wordLaw d) =
      (cloudSize M i : ℝ)⁻¹ • ∫ y,
        remainingFraction d M K t x i y • (y - referenceMean d t x)
        ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x := by
  let f (y : Euc d) := remainingFraction d M K t x i y • (y - referenceMean d t x)
  have hfi : Integrable f (PhysicalChannel.posterior (Cloud.Revised.reference d) t x) :=
    integrable_posterior_remaining_residual hd K t x i
  have hw := (integrable_posterior_iff_referenceLikelihood hd ht x f).mp hfi
  have hp := integral_posterior_eq_referenceLikelihood hd ht x f hfi
  rw [hp, ← integral_smul]
  have he (y : Cloud.Revised.Word d) : wordContribution K t x i y =
      (cloudSize M i : ℝ)⁻¹ • (referenceLikelihood d t x y • f y) := by
    dsimp [wordContribution, f, remainingFraction]
    rw [smul_smul, smul_smul]
    congr 1
    have hdiv : referenceLikelihood d t x y / (cloudSize M i : ℝ) / K =
      referenceLikelihood d t x y / (K * (cloudSize M i : ℝ)) := by ring
    rw [hdiv]
    ring
  simp_rw [he]
  exact integral_word_restriction _ (hw.smul ((cloudSize M i : ℝ)⁻¹))


theorem sum_remainingFraction_eq_removedFraction {d M : ℕ} (hd : 0 < d)
    {t : ℝ} (ht : 0 < t) (K : ℝ) (x y : Euc d) :
    (∑ i : Fin M, remainingFraction d M K t x i y) =
      removedFraction M K (Real.log (referenceLikelihood d t x y)) := by
  rw [removedFraction, Real.exp_log (referenceLikelihood_pos hd ht x y)]
  simpa only [remainingFraction] using Fin.sum_univ_eq_sum_range
    (fun i => 1 - cutoff (referenceLikelihood d t x y / (K * (cloudSize M i : ℝ)))) M

/-- The actual suppression bias is a centered posterior expectation of the source profile. -/
theorem removedNumerator_mean_eq_posterior {d M : ℕ} (hd : 0 < d)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    removedNumeratorMean d M K t x =
      ∫ y, removedFraction M K (Real.log (referenceLikelihood d t x y)) •
        (y - referenceMean d t x) ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x := by
  have hgroup : removedNumeratorMean d M K t x =
      ∑ i : Fin M, ∫ y, remainingFraction d M K t x i y • (y - referenceMean d t x)
        ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x := by
    rw [removedNumeratorMean_eq_sum hd hK ht x, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [integral_wordContribution_eq_posterior hd ht x i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (show (cloudSize M i : ℝ) ≠ 0 by exact_mod_cast (cloudSize_pos M i).ne'), one_smul]
  rw [hgroup, ← integral_finsetSum Finset.univ
    (fun i _ => integrable_posterior_remaining_residual hd K t x i)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← Finset.sum_smul, sum_remainingFraction_eq_removedFraction hd ht K x y]


/-- A cloud's second-moment contribution after the actual posterior conversion. -/
def posteriorWordEnergy (d M : ℕ) (K t : ℝ) (x : Euc d) (i : Fin M) (y : Euc d) : ℝ :=
  (referenceLikelihood d t x y / (cloudSize M i : ℝ)) *
    (remainingFraction d M K t x i y) ^ 2 * ‖y - referenceMean d t x‖ ^ 2

theorem posteriorWordEnergy_nonneg {d M : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (K : ℝ) (x y : Euc d) (i : Fin M) : 0 ≤ posteriorWordEnergy d M K t x i y := by
  unfold posteriorWordEnergy
  exact mul_nonneg (mul_nonneg
    (div_nonneg (referenceLikelihood_pos hd ht x y).le (Nat.cast_nonneg _)) (sq_nonneg _))
    (sq_nonneg _)

theorem measurable_posteriorWordEnergy (d M : ℕ) (K t : ℝ) (x : Euc d) (i : Fin M) :
    Measurable (posteriorWordEnergy d M K t x i) :=
  (((measurable_referenceLikelihood d t x).div_const _).mul
    ((measurable_remainingFraction d M K t x i).pow_const 2)).mul
      ((measurable_id.sub measurable_const).norm.pow_const 2)

/-- The actual source grid suppresses the full sum pointwise by `4K`. -/
theorem sum_posteriorWordEnergy_le {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x y : Euc d) :
    (∑ i : Fin M, posteriorWordEnergy d M K t x i y) ≤
      4 * K * ‖y - referenceMean d t x‖ ^ 2 := by
  unfold posteriorWordEnergy remainingFraction
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Fin.sum_univ_eq_sum_range (fun i => referenceLikelihood d t x y / (cloudSize M i : ℝ) *
    (1 - cutoff (referenceLikelihood d t x y / (K * (cloudSize M i : ℝ)))) ^ 2)]
  exact suppression_sum_le M hK (referenceLikelihood_pos hd ht x y).le

theorem integrable_posterior_residual_sq {d : ℕ} (hd : 0 < d) (t : ℝ) (x : Euc d) :
    Integrable (fun y => ‖y - referenceMean d t x‖ ^ 2)
      (PhysicalChannel.posterior (Cloud.Revised.reference d) t x) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.Revised.reference d) t x
  have hLp : MemLp (fun y => y - referenceMean d t x) 2
      (PhysicalChannel.posterior (Cloud.Revised.reference d) t x) :=
    MemLp.of_bound (by fun_prop) _ (ae_norm_posterior_residual_le hd t x)
  exact hLp.integrable_norm_pow'

theorem integrable_posteriorWordEnergy {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc d) (i : Fin M) :
    Integrable (posteriorWordEnergy d M K t x i)
      (PhysicalChannel.posterior (Cloud.Revised.reference d) t x) := by
  apply ((integrable_posterior_residual_sq hd t x).const_mul (4 * K)).mono'
    (measurable_posteriorWordEnergy d M K t x i).aestronglyMeasurable
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_of_nonneg (posteriorWordEnergy_nonneg hd ht K x y i)]
  apply (Finset.single_le_sum (fun j _ => posteriorWordEnergy_nonneg hd ht K x y j)
    (Finset.mem_univ i)).trans
  exact sum_posteriorWordEnergy_le hd hK ht x y


/-- A word second moment converts with exactly one inverse cloud-size factor. -/
theorem integral_norm_wordContribution_sq_eq_posterior {d M : ℕ} (hd : 0 < d)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc d) (i : Fin M) :
    (∫ y : Cloud.Revised.Word d, ‖wordContribution K t x i y‖ ^ 2 ∂Cloud.Revised.wordLaw d) =
      (cloudSize M i : ℝ)⁻¹ * ∫ y, posteriorWordEnergy d M K t x i y
        ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x := by
  let _ := Cloud.Revised.isProbabilityMeasure_wordLaw hd
  have hfi := integrable_posteriorWordEnergy hd hK ht x i
  have hwi := (integrable_posterior_iff_referenceLikelihood hd ht x
    (posteriorWordEnergy d M K t x i)).mp hfi
  have hp := integral_posterior_eq_referenceLikelihood hd ht x
    (posteriorWordEnergy d M K t x i) hfi
  have _hword := (wordContribution_memLp_two hd hK ht x i).integrable_norm_pow'
  have he (y : Cloud.Revised.Word d) : ‖wordContribution K t x i y‖ ^ 2 =
      (cloudSize M i : ℝ)⁻¹ * (referenceLikelihood d t x y * posteriorWordEnergy d M K t x i y) := by
    dsimp [wordContribution, posteriorWordEnergy, remainingFraction]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hdiv : referenceLikelihood d t x y / (cloudSize M i : ℝ) / K =
        referenceLikelihood d t x y / (K * (cloudSize M i : ℝ)) := by ring
    rw [hdiv]
    have hn : (cloudSize M i : ℝ) ≠ 0 := by exact_mod_cast (cloudSize_pos M i).ne'
    field_simp [hn]
  calc
    _ = ∫ y : Cloud.Revised.Word d, (cloudSize M i : ℝ)⁻¹ *
        (referenceLikelihood d t x y * posteriorWordEnergy d M K t x i y) ∂Cloud.Revised.wordLaw d := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall he
    _ = ∫ y : Euc d, (cloudSize M i : ℝ)⁻¹ *
        (referenceLikelihood d t x y * posteriorWordEnergy d M K t x i y) ∂Cloud.Revised.reference d :=
      integral_word_restriction _ (hwi.const_mul _)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      simpa only [smul_eq_mul] using hp.symm

/-- The actual dense fluctuation bound before the separate M3 covariance estimate. -/
theorem removedNumerator_centered_energy_le {d M : ℕ} (hd : 0 < d)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    (∫ C : Book d M, ‖removedNumerator C K t x - removedNumeratorMean d M K t x‖ ^ 2
      ∂bookLaw d M) ≤
      4 * K * ∫ y, ‖y - referenceMean d t x‖ ^ 2
        ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x := by
  have hgroup : (∑ ij : WordIndex M, ∫ y : Cloud.Revised.Word d, ‖wordContribution K t x ij.1 y‖ ^ 2
      ∂Cloud.Revised.wordLaw d) = ∑ i : Fin M, ∫ y, posteriorWordEnergy d M K t x i y
        ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [integral_norm_wordContribution_sq_eq_posterior hd hK ht x i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀
      (show (cloudSize M i : ℝ) ≠ 0 by exact_mod_cast (cloudSize_pos M i).ne'), one_mul]
  apply (removedNumerator_centered_energy_le_word_energies hd hK ht x).trans
  rw [hgroup, ← integral_finsetSum Finset.univ
    (fun i _ => integrable_posteriorWordEnergy hd hK ht x i)]
  have h := integral_mono
    (integrable_finsetSum (Finset.univ : Finset (Fin M)) (fun i _ => integrable_posteriorWordEnergy hd hK ht x i))
    ((integrable_posterior_residual_sq hd t x).const_mul (4 * K))
    (fun y => sum_posteriorWordEnergy_le (M:=M) hd hK ht x y)
  simpa only [integral_const_mul] using h

end
end DiffusionLower.Dense.Revised
