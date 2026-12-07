import DiffusionLower.Dense.RevisedOracleCore

/-!
# Deterministic physical score error for every revised codebook

The exact ratio density and integrability are exported independently from
the random-book loss/visibility estimate. The unconditional bound for a fixed
book is the stated 2 E at raw variances at least one.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense (cloudSize cloudSize_pos omega cutoff cutoff_le_one cutoff_nonneg
  cutoff_of_le_one cutoff_of_two_le)

theorem smoothedDensity_prior {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) (ht : 0 < t) (x : Euc d) :
    smoothedDensity (prior C beta) t x =
      likelihoodRatio C beta t x * referenceDensity d t x := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  rw [smoothedDensity, integral_prior C hbeta hbeta' _
    (PhysicalChannel.integrable_gaussianKernel _ ht x)]
  change (1 - beta) * referenceDensity d t x +
    ∑ ij, atomWeight M beta ij * gaussianKernel d t (x - (C ij : Euc d)) = _
  unfold likelihoodRatio
  rw [add_mul, mul_assoc, Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  change (omega M beta / (cloudSize M ij.1 : ℝ)) * gaussianKernel d t (x - (C ij : Euc d)) = _
  unfold likelihoodWeight
  have hn : (cloudSize M ij.1 : ℝ) ≠ 0 := by exact_mod_cast (cloudSize_pos M ij.1).ne'
  field_simp [hn, (referenceDensity_pos hd ht x).ne']

theorem smoothed_prior_eq_withDensity {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) (ht : 0 < t) :
    smoothed (prior C beta) t = volume.withDensity (fun x => ENNReal.ofReal
      (likelihoodRatio C beta t x * referenceDensity d t x)) := by
  let _ := isProbabilityMeasure_prior hd hM C hbeta hbeta'
  rw [PhysicalChannel.smoothed_eq_withDensity _ ht]
  congr 1
  funext x
  rw [smoothedDensity_prior hd C hbeta hbeta' ht x]


theorem suppression_nonneg {w K : ℝ} (hw : 0 ≤ w) :
    0 ≤ w * (1 - cutoff (w / K)) :=
  mul_nonneg hw (sub_nonneg.mpr (cutoff_le_one _))

theorem suppression_le_two_mul {w K : ℝ} (hw : 0 ≤ w) (hK : 0 < K) :
    w * (1 - cutoff (w / K)) ≤ 2 * K := by
  by_cases h : w ≤ 2 * K
  · have hc := cutoff_nonneg (w / K)
    nlinarith [cutoff_le_one (w / K)]
  · rw [cutoff_of_two_le ((le_div_iff₀ hK).mpr (le_of_not_ge h))]
    simp only [sub_self, mul_zero]
    positivity

theorem norm_removedNumerator_le {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    ‖removedNumerator C K t x‖ ≤
      Fintype.card (WordIndex M) * (2 * K) * (2 * Real.sqrt d) := by
  classical
  unfold removedNumerator
  calc
    ‖∑ ij, _‖ ≤ ∑ ij, ‖(likelihoodWeight C t x ij *
        (1 - cutoff (likelihoodWeight C t x ij / K))) • posteriorResidual C t x ij‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ij : WordIndex M, (2 * K) * (2 * Real.sqrt d) := by
      apply Finset.sum_le_sum
      intro ij _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (suppression_nonneg (likelihoodWeight_nonneg hd C ht x ij))]
      exact mul_le_mul (suppression_le_two_mul (likelihoodWeight_nonneg hd C ht x ij) hK)
        (norm_posteriorResidual_le hd C t x ij) (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem lossIntegrand_nonneg {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) (K : ℝ)
    (ht : 0 < t) (x : Euc d) : 0 ≤ lossIntegrand C beta K t x := by
  unfold lossIntegrand
  exact div_nonneg (mul_nonneg (referenceDensity_pos hd ht x).le (sq_nonneg _))
    (le_trans (by norm_num) (half_le_likelihoodRatio hd C hbeta hbeta' ht x))

/-- A finite-book domination bound, used only to justify the defining integrals. -/
theorem lossIntegrand_le {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    lossIntegrand C beta K t x ≤
      (2 * (Fintype.card (WordIndex M) * (2 * K) * (2 * Real.sqrt d)) ^ 2) *
        referenceDensity d t x := by
  let B : ℝ := Fintype.card (WordIndex M) * (2 * K) * (2 * Real.sqrt d)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnorm := norm_removedNumerator_le hd C hK ht x
  have hL := half_le_likelihoodRatio hd C hbeta hbeta' ht x
  have hLp : 0 < likelihoodRatio C beta t x := lt_of_lt_of_le (by norm_num) hL
  have hs : ‖removedNumerator C K t x‖ ^ 2 ≤ B ^ 2 := by
    dsimp [B]
    exact sq_le_sq₀ (norm_nonneg _) hB |>.mpr hnorm
  have hratio : ‖removedNumerator C K t x‖ ^ 2 / likelihoodRatio C beta t x ≤ 2 * B ^ 2 := by
    apply (div_le_iff₀ hLp).mpr
    nlinarith [sq_nonneg B]
  calc
    lossIntegrand C beta K t x = referenceDensity d t x *
        (‖removedNumerator C K t x‖ ^ 2 / likelihoodRatio C beta t x) := by
      unfold lossIntegrand
      ring
    _ ≤ referenceDensity d t x * (2 * B ^ 2) :=
      mul_le_mul_of_nonneg_left hratio (referenceDensity_pos hd ht x).le
    _ = _ := by ring

theorem integrable_lossIntegrand {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht : 0 < t) : Integrable (lossIntegrand C beta K t) volume := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  apply ((PhysicalChannel.integrable_smoothedDensity (Cloud.Revised.reference d) ht).const_mul
    (2 * (Fintype.card (WordIndex M) * (2 * K) * (2 * Real.sqrt d)) ^ 2)).mono'
  · exact ((measurable_lossIntegrand hd beta K).comp
      (show Measurable (fun x : Euc d => (C, (t, x))) from by fun_prop)).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (lossIntegrand_nonneg hd C hbeta hbeta' K ht x)]
    exact lossIntegrand_le hd C hbeta hbeta' hK ht x

theorem loss_nonneg {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (K : ℝ) (ht : 0 < t) : 0 ≤ loss C beta K t := by
  unfold loss
  exact mul_nonneg (div_nonneg (sq_nonneg _) (by positivity))
    (integral_nonneg fun x => lossIntegrand_nonneg hd C hbeta hbeta' K ht x)

theorem gate_nonneg {d M : ℕ} (C : Book d M) (beta K E t : ℝ) :
    0 ≤ gate C beta K E t := sub_nonneg.mpr (cutoff_le_one _)

theorem gate_le_one {d M : ℕ} (C : Book d M) (beta K E t : ℝ) :
    gate C beta K E t ≤ 1 := by
  unfold gate
  linarith [cutoff_nonneg (2 * loss C beta K t / E)]

theorem gate_sq_mul_loss_le {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta E t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (K : ℝ) (hE : 0 < E) (ht : 0 < t) :
    (gate C beta K E t) ^ 2 * loss C beta K t ≤ E := by
  have hL := loss_nonneg hd C hbeta hbeta' K ht
  by_cases h : E ≤ loss C beta K t
  · have hcut : cutoff (2 * loss C beta K t / E) = 1 :=
      cutoff_of_two_le ((le_div_iff₀ hE).mpr (by linarith))
    simp only [gate, hcut, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
    exact hE.le
  · have hg0 := gate_nonneg C beta K E t
    have hg1 := gate_le_one C beta K E t
    have hgs : (gate C beta K E t) ^ 2 ≤ 1 := by nlinarith
    calc
      _ ≤ 1 * loss C beta K t := mul_le_mul_of_nonneg_right hgs hL
      _ ≤ E := by simpa using le_of_not_ge h

theorem weighted_oracle_error {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (K E : ℝ) (ht : 0 < t) (x : Euc d) :
    (likelihoodRatio C beta t x * referenceDensity d t x) *
        ‖oracle C beta K E t x - exactScore (prior C beta) t x‖ ^ 2 =
      ((gate C beta K E t) ^ 2 * (omega M beta) ^ 2 / t ^ 2) *
        lossIntegrand C beta K t x := by
  have hL : likelihoodRatio C beta t x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (half_le_likelihoodRatio hd C hbeta hbeta' ht x))
  have he : oracle C beta K E t x - exactScore (prior C beta) t x =
      -((gate C beta K E t * omega M beta / (t * likelihoodRatio C beta t x)) •
        removedNumerator C K t x) := by
    unfold oracle
    rw [ite_eq_left ht]
    abel
  rw [he, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold lossIntegrand
  field_simp [ht.ne', hL]

theorem integrable_weighted_oracle_error {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht : 0 < t) (E : ℝ) :
    Integrable (fun x => (likelihoodRatio C beta t x * referenceDensity d t x) *
      ‖oracle C beta K E t x - exactScore (prior C beta) t x‖ ^ 2) volume := by
  have hi := (integrable_lossIntegrand hd C hbeta hbeta' hK ht).const_mul
    ((gate C beta K E t) ^ 2 * (omega M beta) ^ 2 / t ^ 2)
  exact hi.congr (Filter.Eventually.of_forall fun x =>
    (weighted_oracle_error hd C hbeta hbeta' K E ht x).symm)

/-- Genuine squared-error integrability under the actual target-noisy law. -/
theorem integrable_oracle_error {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht : 0 < t) (E : ℝ) :
    Integrable (fun x => ‖oracle C beta K E t x - exactScore (prior C beta) t x‖ ^ 2)
      (smoothed (prior C beta) t) := by
  rw [smoothed_prior_eq_withDensity hd hM C hbeta (by linarith) ht]
  have hD : Measurable (fun x : Euc d => ENNReal.ofReal
      (likelihoodRatio C beta t x * referenceDensity d t x)) :=
    (((measurable_likelihoodRatio hd beta).mul
      ((measurable_referenceDensity hd).comp measurable_snd)).comp
      (show Measurable (fun x : Euc d => (C, (t, x))) from by fun_prop)).ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul' hD
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  convert integrable_weighted_oracle_error hd C hbeta hbeta' hK ht E using 1
  funext x
  rw [ENNReal.toReal_ofReal (mul_nonneg
    (le_trans (by norm_num) (half_le_likelihoodRatio hd C hbeta hbeta' ht x))
    (referenceDensity_pos hd ht x).le), smul_eq_mul]

/-- The exact physical target-noisy energy identity, before applying the gate. -/
theorem oracle_energy_identity {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht : 0 < t) (E : ℝ) :
    t * (∫ x, ‖oracle C beta K E t x - exactScore (prior C beta) t x‖ ^ 2
      ∂smoothed (prior C beta) t) =
      (gate C beta K E t) ^ 2 * ((t + 1) / t) * loss C beta K t := by
  have _hi := integrable_oracle_error hd hM C hbeta hbeta' hK ht E
  have _hw := integrable_weighted_oracle_error hd C hbeta hbeta' hK ht E
  rw [smoothed_prior_eq_withDensity hd hM C hbeta (by linarith) ht,
    integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [ENNReal.toReal_ofReal (mul_nonneg
      (le_trans (by norm_num) (half_le_likelihoodRatio hd C hbeta hbeta' ht _))
      (referenceDensity_pos hd ht _).le), smul_eq_mul,
      weighted_oracle_error hd C hbeta hbeta' K E ht]
    rw [integral_const_mul]
    unfold loss
    field_simp [ht.ne', (add_pos ht zero_lt_one).ne']
  · exact (((measurable_likelihoodRatio hd beta).mul
      ((measurable_referenceDensity hd).comp measurable_snd)).comp
      (show Measurable (fun x : Euc d => (C, (t, x))) from by fun_prop)).ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- The outer cutoff enforces the source's error budget for every book. -/
theorem oracle_energy_le {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {beta K t E : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (htt0 : 1 ≤ t) (hE : 0 < E) :
    t * (∫ x, ‖oracle C beta K E t x - exactScore (prior C beta) t x‖ ^ 2
      ∂smoothed (prior C beta) t) ≤ 2 * E := by
  have ht : 0 < t := lt_of_lt_of_le (show (0:ℝ) < 1 by norm_num) htt0
  rw [oracle_energy_identity hd hM C hbeta hbeta' hK ht E]
  have hL := loss_nonneg hd C hbeta hbeta' K ht
  have hg := gate_sq_mul_loss_le hd C hbeta hbeta' K hE ht
  have hr : (t + 1) / t ≤ 2 := (div_le_iff₀ ht).mpr (by linarith)
  calc
    _ = ((gate C beta K E t) ^ 2 * loss C beta K t) * ((t + 1) / t) := by ring
    _ ≤ E * 2 := mul_le_mul hg hr (by positivity) hE.le
    _ = 2 * E := by ring


end
end DiffusionLower.Dense.Revised
