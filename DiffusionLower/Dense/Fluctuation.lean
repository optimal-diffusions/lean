import DiffusionLower.Dense.IndependentSums
import DiffusionLower.Dense.WeightVisibility

/-!
# Actual dense fluctuations and posterior centering

Source: `main_lower.tex`, the fluctuation/bias split in `lem:dense-loss`.
The posterior covariance and Poincaré estimates are separate suppliers.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace DiffusionLower.Dense
noncomputable section

/-- The actual reference-posterior likelihood relative to the reference prior. -/
def referenceLikelihood (m : ℕ) (t : ℝ) (x y : Euc m) : ℝ :=
  gaussianKernel m t (x - y) / referenceDensity m t x

/-- One suppressed contribution from a word in cloud `i`. -/
def wordContribution {m : ℕ} (K t : ℝ) (x : Euc m) (i : Fin m) (y : Word m) : Euc m :=
  let w := referenceLikelihood m t x y / (cloudSize m i : ℝ)
  (w * (1 - cutoff (w / K))) • ((y : Euc m) - referenceMean m t x)

/-- The actual mean of the removed numerator over the independent books. -/
def removedNumeratorMean (m : ℕ) (K t : ℝ) (x : Euc m) : Euc m :=
  ∫ C : Book m, removedNumerator C K t x ∂bookLaw m

theorem referenceLikelihood_pos {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x y : Euc m) : 0 < referenceLikelihood m t x y :=
  div_pos (gaussianKernel_pos ht _) (referenceDensity_pos hm ht x)

theorem measurable_referenceLikelihood (m : ℕ) (t : ℝ) (x : Euc m) :
    Measurable (referenceLikelihood m t x) := by
  unfold referenceLikelihood gaussianKernel
  fun_prop

theorem integrable_referenceLikelihood {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) : Integrable (referenceLikelihood m t x) (Cloud.reference m) := by
  have := Cloud.isProbabilityMeasure_reference hm
  exact (PhysicalChannel.integrable_gaussianKernel (Cloud.reference m) ht x).div_const _

theorem referenceLikelihood_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x y : Euc m) : referenceLikelihood m t x y ≤
      PhysicalChannel.densityConstant m t / referenceDensity m t x := by
  apply div_le_div_of_nonneg_right ?_ (referenceDensity_pos hm ht x).le
  rw [PhysicalChannel.gaussianKernel_eq_quadratic ht]
  exact mul_le_of_le_one_right (PhysicalChannel.densityConstant_pos ht).le
    (SqrtDiffusion.Channel.quadraticWeight_le_one _ _ _)

theorem posterior_residual_integral_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (t : ℝ) (x : Euc m) :
    (∫ y : Euc m, y - referenceMean m t x
      ∂PhysicalChannel.posterior (Cloud.reference m) t x) = 0 := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.reference m) t x
  have hb := (PhysicalChannel.posterior_absolutelyContinuous (Cloud.reference m) t x).ae_le
    (ae_norm_reference_le m)
  have hi : Integrable id (PhysicalChannel.posterior (Cloud.reference m) t x) :=
    (MemLp.of_bound (p := 2) (by fun_prop) _ hb).integrable (by norm_num)
  change (∫ y : Euc m, id y - referenceMean m t x
    ∂PhysicalChannel.posterior (Cloud.reference m) t x) = 0
  rw [integral_sub hi (integrable_const _), integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  exact sub_self _

theorem measurable_wordContribution {m : ℕ} (K t : ℝ)
    (x : Euc m) (i : Fin m) : Measurable (wordContribution K t x i) := by
  unfold wordContribution
  exact (((measurable_referenceLikelihood m t x).comp (by fun_prop)).div_const _ |>.mul
    (measurable_const.sub (contDiff_cutoff.continuous.measurable.comp
      ((((measurable_referenceLikelihood m t x).comp (by fun_prop)).div_const _).div_const K)))).smul
    (measurable_subtype_coe.sub measurable_const)

theorem norm_wordContribution_le {m : ℕ} (hm : 1 ≤ m) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc m) (i : Fin m) (y : Word m) :
    ‖wordContribution K t x i y‖ ≤ (2 * K) * (6 * Real.sqrt m) := by
  let w := referenceLikelihood m t x y / (cloudSize m i : ℝ)
  have hw : 0 ≤ w := div_nonneg (referenceLikelihood_pos hm ht x y).le (Nat.cast_nonneg _)
  have hR : ‖(y : Euc m) - referenceMean m t x‖ ≤ 6 * Real.sqrt m := by
    apply (norm_sub_le _ _).trans
    linarith [norm_word y, norm_referenceMean_le hm t x]
  change ‖(w * (1 - cutoff (w / K))) • ((y : Euc m) - referenceMean m t x)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (suppression_nonneg hw)]
  exact mul_le_mul (suppression_le_two_mul hw hK) hR (norm_nonneg _) (by positivity)

theorem removedNumerator_eq_sum_wordContribution {m : ℕ} (C : Book m)
    (K t : ℝ) (x : Euc m) :
    removedNumerator C K t x = ∑ ij : WordIndex m, wordContribution K t x ij.1 (C ij) := by
  unfold removedNumerator
  apply Finset.sum_congr rfl
  intro ij _
  have he : referenceLikelihood m t x (C ij) / (cloudSize m ij.1 : ℝ) =
      likelihoodWeight C t x ij := by unfold referenceLikelihood likelihoodWeight; ring
  simp only [wordContribution, he, posteriorResidual]


theorem wordContribution_memLp_two {m : ℕ} (hm : 1 ≤ m) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc m) (i : Fin m) :
    MemLp (wordContribution K t x i) 2 (wordLaw m) := by
  have := isProbabilityMeasure_wordLaw hm
  exact bounded_vector_memLp_two (wordLaw m) (measurable_wordContribution K t x i)
    ((2 * K) * (6 * Real.sqrt m)) (norm_wordContribution_le hm hK ht x i)

theorem removedNumeratorMean_eq_sum {m : ℕ} (hm : 1 ≤ m) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    removedNumeratorMean m K t x =
      ∑ ij : WordIndex m, ∫ y : Word m, wordContribution K t x ij.1 y ∂wordLaw m := by
  have := isProbabilityMeasure_wordLaw hm
  unfold removedNumeratorMean bookLaw
  simp_rw [removedNumerator_eq_sum_wordContribution]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro ij _
    exact integral_comp_eval (wordContribution_memLp_two hm hK ht x ij.1).aestronglyMeasurable
  · intro ij _
    exact ((wordContribution_memLp_two hm hK ht x ij.1).comp_measurePreserving
      (measurePreserving_eval (fun _ : WordIndex m => wordLaw m) ij)).integrable (by norm_num)

private theorem centered_word_sum_eq {m : ℕ} (hm : 1 ≤ m) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc m) (C : Book m) :
    (∑ ij : WordIndex m, (wordContribution K t x ij.1 (C ij) -
      ∫ y : Word m, wordContribution K t x ij.1 y ∂wordLaw m)) =
      removedNumerator C K t x - removedNumeratorMean m K t x := by
  rw [Finset.sum_sub_distrib, removedNumeratorMean_eq_sum hm hK ht x,
    removedNumerator_eq_sum_wordContribution]

/-- Actual independent-sum fluctuation bound before changing to posterior coordinates. -/
theorem removedNumerator_centered_energy_le_word_energies {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    (∫ C : Book m, ‖removedNumerator C K t x - removedNumeratorMean m K t x‖ ^ 2
      ∂bookLaw m) ≤
      ∑ ij : WordIndex m, ∫ y : Word m, ‖wordContribution K t x ij.1 y‖ ^ 2 ∂wordLaw m := by
  have := isProbabilityMeasure_wordLaw hm
  have h := independent_centered_sum_energy_le (wordLaw m)
    (F := fun ij : WordIndex m => wordContribution K t x ij.1)
    (fun ij => measurable_wordContribution K t x ij.1)
    (fun _ => (2 * K) * (6 * Real.sqrt m)) (fun ij => norm_wordContribution_le hm hK ht x ij.1)
  simpa only [centered_word_sum_eq hm hK ht x, bookLaw] using h

/-- Exact actual fluctuation/bias decomposition, with the actual book mean. -/
theorem removedNumerator_energy_eq_centered_add_bias {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    (∫ C : Book m, ‖removedNumerator C K t x‖ ^ 2 ∂bookLaw m) =
      (∫ C : Book m, ‖removedNumerator C K t x - removedNumeratorMean m K t x‖ ^ 2
        ∂bookLaw m) + ‖removedNumeratorMean m K t x‖ ^ 2 := by
  have := isProbabilityMeasure_wordLaw hm
  have h := independent_sum_energy_eq_centered_add_bias (wordLaw m)
    (F := fun ij : WordIndex m => wordContribution K t x ij.1)
    (fun ij => measurable_wordContribution K t x ij.1)
    (fun _ => (2 * K) * (6 * Real.sqrt m)) (fun ij => norm_wordContribution_le hm hK ht x ij.1)
  rw [← removedNumeratorMean_eq_sum hm hK ht x] at h
  simpa only [centered_word_sum_eq hm hK ht x, ← removedNumerator_eq_sum_wordContribution,
    bookLaw] using h

/-- Physical posterior integrability is exactly likelihood-weighted prior integrability. -/
theorem integrable_posterior_iff_referenceLikelihood {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < t) (x : Euc m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Euc m → E) :
    Integrable f (PhysicalChannel.posterior (Cloud.reference m) t x) ↔
      Integrable (fun y => referenceLikelihood m t x y • f y) (Cloud.reference m) := by
  have := Cloud.isProbabilityMeasure_reference hm
  rw [PhysicalChannel.posterior_eq_withDensity _ ht x]
  change Integrable f ((Cloud.reference m).withDensity
      (fun y => ENNReal.ofReal (referenceLikelihood m t x y))) ↔ _
  have h := integrable_withDensity_iff_integrable_smul' (μ := Cloud.reference m)
    (measurable_referenceLikelihood m t x).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (g := f)
  simpa only [ENNReal.toReal_ofReal (referenceLikelihood_pos hm ht x _).le] using h

/-- Integrate a genuinely integrable function under the actual physical posterior. -/
theorem integral_posterior_eq_referenceLikelihood {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < t) (x : Euc m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Euc m → E) (hf : Integrable f (PhysicalChannel.posterior (Cloud.reference m) t x)) :
    (∫ y, f y ∂PhysicalChannel.posterior (Cloud.reference m) t x) =
      ∫ y, referenceLikelihood m t x y • f y ∂Cloud.reference m := by
  have := Cloud.isProbabilityMeasure_reference hm
  have _hweighted := (integrable_posterior_iff_referenceLikelihood hm ht x f).mp hf
  rw [PhysicalChannel.posterior_eq_withDensity _ ht x,
    integral_withDensity_eq_integral_toReal_smul]
  · change (∫ y, (ENNReal.ofReal (referenceLikelihood m t x y)).toReal • f y
      ∂Cloud.reference m) = _
    simp_rw [ENNReal.toReal_ofReal (referenceLikelihood_pos hm ht x _).le]
  · exact (measurable_referenceLikelihood m t x).ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top


/-- A cloud's remaining scalar suppression fraction in the actual posterior. -/
def remainingFraction (m : ℕ) (K t : ℝ) (x : Euc m) (i : Fin m) (y : Euc m) : ℝ :=
  1 - cutoff (referenceLikelihood m t x y / (K * (cloudSize m i : ℝ)))

theorem remainingFraction_nonneg (m : ℕ) (K t : ℝ) (x : Euc m) (i : Fin m) (y : Euc m) :
    0 ≤ remainingFraction m K t x i y := sub_nonneg.mpr (cutoff_le_one _)

theorem remainingFraction_le_one (m : ℕ) (K t : ℝ) (x : Euc m) (i : Fin m) (y : Euc m) :
    remainingFraction m K t x i y ≤ 1 := by
  unfold remainingFraction
  linarith [cutoff_nonneg (referenceLikelihood m t x y / (K * (cloudSize m i : ℝ)))]

theorem measurable_remainingFraction (m : ℕ) (K t : ℝ) (x : Euc m) (i : Fin m) :
    Measurable (remainingFraction m K t x i) :=
  measurable_const.sub (contDiff_cutoff.continuous.measurable.comp
    ((measurable_referenceLikelihood m t x).div_const _))

theorem ae_norm_posterior_residual_le {m : ℕ} (hm : 1 ≤ m) (t : ℝ) (x : Euc m) :
    ∀ᵐ y ∂PhysicalChannel.posterior (Cloud.reference m) t x,
      ‖y - referenceMean m t x‖ ≤ 6 * Real.sqrt m := by
  have := Cloud.isProbabilityMeasure_reference hm
  have hb := (PhysicalChannel.posterior_absolutelyContinuous (Cloud.reference m) t x).ae_le
    (ae_norm_reference_le m)
  filter_upwards [hb] with y hy
  apply (norm_sub_le _ _).trans
  linarith [norm_referenceMean_le hm t x]

theorem integrable_posterior_remaining_residual {m : ℕ} (hm : 1 ≤ m)
    (K t : ℝ) (x : Euc m) (i : Fin m) :
    Integrable (fun y => remainingFraction m K t x i y • (y - referenceMean m t x))
      (PhysicalChannel.posterior (Cloud.reference m) t x) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.reference m) t x
  apply (MemLp.of_bound (p := 2)
    (((measurable_remainingFraction m K t x i).smul (measurable_id.sub measurable_const)).aestronglyMeasurable)
    (6 * Real.sqrt m) ?_).integrable (by norm_num)
  filter_upwards [ae_norm_posterior_residual_le hm t x] with y hy
  change ‖remainingFraction m K t x i y • (y - referenceMean m t x)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (remainingFraction_nonneg m K t x i y)]
  exact (mul_le_mul_of_nonneg_right (remainingFraction_le_one m K t x i y) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hy)

private theorem integral_word_restriction {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Euc m → E) (hf : Integrable f (Cloud.reference m)) :
    (∫ y : Word m, f y ∂wordLaw m) = ∫ y, f y ∂Cloud.reference m := by
  have h := integral_map
    (show AEMeasurable (Subtype.val : Word m → Euc m) (wordLaw m) from by fun_prop)
    (show AEStronglyMeasurable f ((wordLaw m).map Subtype.val) from by
      rw [map_wordLaw]
      exact hf.aestronglyMeasurable)
  rw [map_wordLaw] at h
  exact h.symm

/-- Each word expectation converts to one posterior contribution with its actual `1/n_i`. -/
theorem integral_wordContribution_eq_posterior {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (ht : 0 < t) (x : Euc m) (i : Fin m) :
    (∫ y : Word m, wordContribution K t x i y ∂wordLaw m) =
      (cloudSize m i : ℝ)⁻¹ • ∫ y,
        remainingFraction m K t x i y • (y - referenceMean m t x)
        ∂PhysicalChannel.posterior (Cloud.reference m) t x := by
  let f (y : Euc m) := remainingFraction m K t x i y • (y - referenceMean m t x)
  have hfi : Integrable f (PhysicalChannel.posterior (Cloud.reference m) t x) :=
    integrable_posterior_remaining_residual hm K t x i
  have hw := (integrable_posterior_iff_referenceLikelihood hm ht x f).mp hfi
  have hp := integral_posterior_eq_referenceLikelihood hm ht x f hfi
  rw [hp, ← integral_smul]
  have he (y : Word m) : wordContribution K t x i y =
      (cloudSize m i : ℝ)⁻¹ • (referenceLikelihood m t x y • f y) := by
    dsimp [wordContribution, f, remainingFraction]
    rw [smul_smul, smul_smul]
    congr 1
    have hdiv : referenceLikelihood m t x y / (cloudSize m i : ℝ) / K =
      referenceLikelihood m t x y / (K * (cloudSize m i : ℝ)) := by ring
    rw [hdiv]
    ring
  simp_rw [he]
  exact integral_word_restriction _ (hw.smul ((cloudSize m i : ℝ)⁻¹))


theorem sum_remainingFraction_eq_removedFraction {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < t) (K : ℝ) (x y : Euc m) :
    (∑ i : Fin m, remainingFraction m K t x i y) =
      removedFraction m K (Real.log (referenceLikelihood m t x y)) := by
  rw [removedFraction, Real.exp_log (referenceLikelihood_pos hm ht x y)]
  simpa only [remainingFraction] using Fin.sum_univ_eq_sum_range
    (fun i => 1 - cutoff (referenceLikelihood m t x y / (K * (cloudSize m i : ℝ)))) m

/-- The actual suppression bias is a centered posterior expectation of the source profile. -/
theorem removedNumerator_mean_eq_posterior {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    removedNumeratorMean m K t x =
      ∫ y, removedFraction m K (Real.log (referenceLikelihood m t x y)) •
        (y - referenceMean m t x) ∂PhysicalChannel.posterior (Cloud.reference m) t x := by
  have hgroup : removedNumeratorMean m K t x =
      ∑ i : Fin m, ∫ y, remainingFraction m K t x i y • (y - referenceMean m t x)
        ∂PhysicalChannel.posterior (Cloud.reference m) t x := by
    rw [removedNumeratorMean_eq_sum hm hK ht x, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [integral_wordContribution_eq_posterior hm ht x i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (show (cloudSize m i : ℝ) ≠ 0 by exact_mod_cast (cloudSize_pos m i).ne'), one_smul]
  rw [hgroup, ← integral_finsetSum Finset.univ
    (fun i _ => integrable_posterior_remaining_residual hm K t x i)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← Finset.sum_smul, sum_remainingFraction_eq_removedFraction hm ht K x y]


/-- A cloud's second-moment contribution after the actual posterior conversion. -/
def posteriorWordEnergy (m : ℕ) (K t : ℝ) (x : Euc m) (i : Fin m) (y : Euc m) : ℝ :=
  (referenceLikelihood m t x y / (cloudSize m i : ℝ)) *
    (remainingFraction m K t x i y) ^ 2 * ‖y - referenceMean m t x‖ ^ 2

theorem posteriorWordEnergy_nonneg {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (K : ℝ) (x y : Euc m) (i : Fin m) : 0 ≤ posteriorWordEnergy m K t x i y := by
  unfold posteriorWordEnergy
  exact mul_nonneg (mul_nonneg
    (div_nonneg (referenceLikelihood_pos hm ht x y).le (Nat.cast_nonneg _)) (sq_nonneg _))
    (sq_nonneg _)

theorem measurable_posteriorWordEnergy (m : ℕ) (K t : ℝ) (x : Euc m) (i : Fin m) :
    Measurable (posteriorWordEnergy m K t x i) :=
  (((measurable_referenceLikelihood m t x).div_const _).mul
    ((measurable_remainingFraction m K t x i).pow_const 2)).mul
      ((measurable_id.sub measurable_const).norm.pow_const 2)

/-- The actual source grid suppresses the full sum pointwise by `4K`. -/
theorem sum_posteriorWordEnergy_le {m : ℕ} (hm : 1 ≤ m) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x y : Euc m) :
    (∑ i : Fin m, posteriorWordEnergy m K t x i y) ≤
      4 * K * ‖y - referenceMean m t x‖ ^ 2 := by
  unfold posteriorWordEnergy remainingFraction
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Fin.sum_univ_eq_sum_range (fun i => referenceLikelihood m t x y / (cloudSize m i : ℝ) *
    (1 - cutoff (referenceLikelihood m t x y / (K * (cloudSize m i : ℝ)))) ^ 2)]
  exact suppression_sum_le m hK (referenceLikelihood_pos hm ht x y).le

theorem integrable_posterior_residual_sq {m : ℕ} (hm : 1 ≤ m) (t : ℝ) (x : Euc m) :
    Integrable (fun y => ‖y - referenceMean m t x‖ ^ 2)
      (PhysicalChannel.posterior (Cloud.reference m) t x) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.reference m) t x
  have hLp : MemLp (fun y => y - referenceMean m t x) 2
      (PhysicalChannel.posterior (Cloud.reference m) t x) :=
    MemLp.of_bound (by fun_prop) _ (ae_norm_posterior_residual_le hm t x)
  exact hLp.integrable_norm_pow'

theorem integrable_posteriorWordEnergy {m : ℕ} (hm : 1 ≤ m) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc m) (i : Fin m) :
    Integrable (posteriorWordEnergy m K t x i)
      (PhysicalChannel.posterior (Cloud.reference m) t x) := by
  apply ((integrable_posterior_residual_sq hm t x).const_mul (4 * K)).mono'
    (measurable_posteriorWordEnergy m K t x i).aestronglyMeasurable
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_of_nonneg (posteriorWordEnergy_nonneg hm ht K x y i)]
  apply (Finset.single_le_sum (fun j _ => posteriorWordEnergy_nonneg hm ht K x y j)
    (Finset.mem_univ i)).trans
  exact sum_posteriorWordEnergy_le hm hK ht x y


/-- A word second moment converts with exactly one inverse cloud-size factor. -/
theorem integral_norm_wordContribution_sq_eq_posterior {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc m) (i : Fin m) :
    (∫ y : Word m, ‖wordContribution K t x i y‖ ^ 2 ∂wordLaw m) =
      (cloudSize m i : ℝ)⁻¹ * ∫ y, posteriorWordEnergy m K t x i y
        ∂PhysicalChannel.posterior (Cloud.reference m) t x := by
  have := isProbabilityMeasure_wordLaw hm
  have hfi := integrable_posteriorWordEnergy hm hK ht x i
  have hwi := (integrable_posterior_iff_referenceLikelihood hm ht x
    (posteriorWordEnergy m K t x i)).mp hfi
  have hp := integral_posterior_eq_referenceLikelihood hm ht x
    (posteriorWordEnergy m K t x i) hfi
  have _hword := (wordContribution_memLp_two hm hK ht x i).integrable_norm_pow'
  have he (y : Word m) : ‖wordContribution K t x i y‖ ^ 2 =
      (cloudSize m i : ℝ)⁻¹ * (referenceLikelihood m t x y * posteriorWordEnergy m K t x i y) := by
    dsimp [wordContribution, posteriorWordEnergy, remainingFraction]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hdiv : referenceLikelihood m t x y / (cloudSize m i : ℝ) / K =
        referenceLikelihood m t x y / (K * (cloudSize m i : ℝ)) := by ring
    rw [hdiv]
    have hn : (cloudSize m i : ℝ) ≠ 0 := by exact_mod_cast (cloudSize_pos m i).ne'
    field_simp [hn]
  calc
    _ = ∫ y : Word m, (cloudSize m i : ℝ)⁻¹ *
        (referenceLikelihood m t x y * posteriorWordEnergy m K t x i y) ∂wordLaw m := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall he
    _ = ∫ y : Euc m, (cloudSize m i : ℝ)⁻¹ *
        (referenceLikelihood m t x y * posteriorWordEnergy m K t x i y) ∂Cloud.reference m :=
      integral_word_restriction _ (hwi.const_mul _)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      simpa only [smul_eq_mul] using hp.symm

/-- The actual dense fluctuation bound before the separate M3 covariance estimate. -/
theorem removedNumerator_centered_energy_le {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    (∫ C : Book m, ‖removedNumerator C K t x - removedNumeratorMean m K t x‖ ^ 2
      ∂bookLaw m) ≤
      4 * K * ∫ y, ‖y - referenceMean m t x‖ ^ 2
        ∂PhysicalChannel.posterior (Cloud.reference m) t x := by
  have hgroup : (∑ ij : WordIndex m, ∫ y : Word m, ‖wordContribution K t x ij.1 y‖ ^ 2
      ∂wordLaw m) = ∑ i : Fin m, ∫ y, posteriorWordEnergy m K t x i y
        ∂PhysicalChannel.posterior (Cloud.reference m) t x := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [integral_norm_wordContribution_sq_eq_posterior hm hK ht x i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀
      (show (cloudSize m i : ℝ) ≠ 0 by exact_mod_cast (cloudSize_pos m i).ne'), one_mul]
  apply (removedNumerator_centered_energy_le_word_energies hm hK ht x).trans
  rw [hgroup, ← integral_finsetSum Finset.univ
    (fun i _ => integrable_posteriorWordEnergy hm hK ht x i)]
  have h := integral_mono
    (integrable_finsetSum _ (fun i _ => integrable_posteriorWordEnergy hm hK ht x i))
    ((integrable_posterior_residual_sq hm t x).const_mul (4 * K))
    (fun y => sum_posteriorWordEnergy_le hm hK ht x y)
  simpa only [integral_const_mul] using h

end
end DiffusionLower.Dense
