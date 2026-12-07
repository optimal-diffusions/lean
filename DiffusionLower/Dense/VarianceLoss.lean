import DiffusionLower.Dense.Oracle
import DiffusionLower.Dense.CloudVariance

/-!
# Actual dense-loss replacement variance

All quantities are the literal physical Gaussian integrals from `Dense.Oracle`.
No normalization, replacement, loss integrability, or variance estimate is an
assumption. The word carrier is the source's actual public ball.
-/

namespace DiffusionLower.Dense

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Cancel the actual reference density before using the Gaussian mass identity. -/
theorem referenceDensity_mul_likelihoodWeight {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {t : ℝ} (ht : 0 < t) (x : Euc m) (ij : WordIndex m) :
    referenceDensity m t x * likelihoodWeight C t x ij =
      gaussianKernel m t (x-(C ij : Euc m))/(cloudSize m ij.1 : ℝ) := by
  unfold likelihoodWeight
  field_simp [ne_of_gt (referenceDensity_pos hm ht x)]

/-- The weight is genuinely integrable in the observation variable after
multiplication by the actual reference density. -/
theorem integrable_referenceDensity_mul_likelihoodWeight {m : ℕ} (hm : 1 ≤ m)
    (C : Book m) {t : ℝ} (ht : 0 < t) (ij : WordIndex m) :
    Integrable (fun x => referenceDensity m t x * likelihoodWeight C t x ij) volume := by
  simp_rw [referenceDensity_mul_likelihoodWeight hm C ht]
  have hi := (PhysicalChannel.integrable_smoothedDensity (Measure.dirac (C ij : Euc m)) ht).div_const
    (cloudSize m ij.1 : ℝ)
  simpa only [smoothedDensity_dirac] using hi

/-- Both the old and new word weights have this exact observation integral. -/
theorem integral_referenceDensity_mul_likelihoodWeight {m : ℕ} (hm : 1 ≤ m)
    (C : Book m) {t : ℝ} (ht : 0 < t) (ij : WordIndex m) :
    (∫ x, referenceDensity m t x * likelihoodWeight C t x ij ∂volume) =
      1/(cloudSize m ij.1 : ℝ) := by
  simp_rw [referenceDensity_mul_likelihoodWeight hm C ht]
  rw [integral_div]
  simpa only [smoothedDensity_dirac] using
    congrArg (fun z : ℝ => z/(cloudSize m ij.1 : ℝ))
      (PhysicalChannel.integral_smoothedDensity (Measure.dirac (C ij : Euc m)) ht)

/-- A global finite bound supplies genuine second moments in the book variable;
it is not the statistical mean-loss bound. -/
theorem loss_le_uniform {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta K t0 t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 0 < K) (ht0 : 0 < t0) (ht : 0 < t) :
    loss C beta K t0 t ≤ (omega m beta)^2/(t+t0) *
      (2*(Fintype.card (WordIndex m)*(2*K)*(6*Real.sqrt m))^2) := by
  have := Cloud.isProbabilityMeasure_reference hm
  unfold loss
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi := integral_mono (integrable_lossIntegrand hm C hbeta hbeta' hK ht)
    ((PhysicalChannel.integrable_smoothedDensity (Cloud.reference m) ht).const_mul
      (2*(Fintype.card (WordIndex m)*(2*K)*(6*Real.sqrt m))^2))
    (fun x => lossIntegrand_le hm C hbeta hbeta' hK ht x)
  simpa only [referenceDensity, integral_const_mul,
    PhysicalChannel.integral_smoothedDensity _ ht, mul_one] using hi

/-- Suppression never increases the actual aggregate's weighted-radius bound. -/
theorem norm_removedNumerator_le_weight_sum {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {t : ℝ} (ht : 0 < t) (K : ℝ) (x : Euc m) :
    ‖removedNumerator C K t x‖ ≤
      (6*Real.sqrt m)*∑ ij, likelihoodWeight C t x ij := by
  classical
  unfold removedNumerator
  calc
    _ ≤ ∑ ij, ‖(likelihoodWeight C t x ij*(1-cutoff (likelihoodWeight C t x ij/K))) •
      posteriorResidual C t x ij‖ := norm_sum_le _ _
    _ ≤ ∑ ij, likelihoodWeight C t x ij*(6*Real.sqrt m) := by
      apply Finset.sum_le_sum
      intro ij _
      have hw := likelihoodWeight_nonneg hm C ht x ij
      have hc0 := cutoff_nonneg (likelihoodWeight C t x ij/K)
      have hc1 := cutoff_le_one (likelihoodWeight C t x ij/K)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (suppression_nonneg hw)]
      apply (mul_le_mul_of_nonneg_right (show
        likelihoodWeight C t x ij*(1-cutoff (likelihoodWeight C t x ij/K)) ≤
          likelihoodWeight C t x ij by nlinarith) (norm_nonneg _)).trans
      exact mul_le_mul_of_nonneg_left (norm_posteriorResidual_le hm C t x ij) hw
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The actual aggregate belongs to the positive-denominator perspective cone. -/
theorem omega_norm_removedNumerator_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (ht : 0 < t) (K : ℝ) (x : Euc m) :
    omega m beta*‖removedNumerator C K t x‖ ≤
      (6*Real.sqrt m)*likelihoodRatio C beta t x := by
  have hω : 0 ≤ omega m beta := by unfold omega; positivity
  have hnorm := mul_le_mul_of_nonneg_left
    (norm_removedNumerator_le_weight_sum hm C ht K x) hω
  unfold likelihoodRatio
  have hR : 0 ≤ 6*Real.sqrt (m : ℝ) := by positivity
  nlinarith [mul_nonneg hR (show 0 ≤ 1-beta by linarith)]

/-- Only the replaced index contributes to the change of the actual numerator. -/
theorem removedNumerator_update_sub {m : ℕ} (C : Book m) (ij : WordIndex m)
    (y : Word m) (K t : ℝ) (x : Euc m) :
    removedNumerator (Function.update C ij y) K t x - removedNumerator C K t x =
      (likelihoodWeight (Function.update C ij y) t x ij *
        (1-cutoff (likelihoodWeight (Function.update C ij y) t x ij/K))) •
          posteriorResidual (Function.update C ij y) t x ij -
      (likelihoodWeight C t x ij*(1-cutoff (likelihoodWeight C t x ij/K))) •
        posteriorResidual C t x ij := by
  classical
  unfold removedNumerator
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_single ij
  · intro j _ hji
    simp only [likelihoodWeight, posteriorResidual, Function.update_of_ne hji, sub_self]
  · simp

/-- Actual aggregate numerator sensitivity for one replacement word. -/
theorem norm_removedNumerator_update_sub_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    (ij : WordIndex m) (y : Word m) {t : ℝ} (ht : 0 < t) (K : ℝ) (x : Euc m) :
    ‖removedNumerator (Function.update C ij y) K t x - removedNumerator C K t x‖ ≤
      (6*Real.sqrt m)*(likelihoodWeight C t x ij +
        likelihoodWeight (Function.update C ij y) t x ij) := by
  let C' := Function.update C ij y
  have hterm (D : Book m) :
      ‖(likelihoodWeight D t x ij*(1-cutoff (likelihoodWeight D t x ij/K))) •
        posteriorResidual D t x ij‖ ≤ likelihoodWeight D t x ij*(6*Real.sqrt m) := by
    have hw := likelihoodWeight_nonneg hm D ht x ij
    have hc0 := cutoff_nonneg (likelihoodWeight D t x ij/K)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (suppression_nonneg hw)]
    apply (mul_le_mul_of_nonneg_right (show
      likelihoodWeight D t x ij*(1-cutoff (likelihoodWeight D t x ij/K)) ≤
        likelihoodWeight D t x ij by nlinarith) (norm_nonneg _)).trans
    exact mul_le_mul_of_nonneg_left (norm_posteriorResidual_le hm D t x ij) hw
  rw [removedNumerator_update_sub]
  apply (norm_sub_le _ _).trans
  have h1 := hterm C'
  have h2 := hterm C
  dsimp [C'] at h1
  nlinarith

/-- Only one actual weight changes in the denominator's finite sum. -/
theorem likelihoodRatio_update_sub {m : ℕ} (C : Book m) (ij : WordIndex m)
    (y : Word m) (beta t : ℝ) (x : Euc m) :
    likelihoodRatio (Function.update C ij y) beta t x - likelihoodRatio C beta t x =
      omega m beta*(likelihoodWeight (Function.update C ij y) t x ij-
        likelihoodWeight C t x ij) := by
  classical
  unfold likelihoodRatio
  have hsum : (∑ j, likelihoodWeight (Function.update C ij y) t x j) -
      ∑ j, likelihoodWeight C t x j =
      likelihoodWeight (Function.update C ij y) t x ij-likelihoodWeight C t x ij := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single ij
    · intro j _ hji
      simp only [likelihoodWeight, Function.update_of_ne hji, sub_self]
    · simp
  calc
    _ = omega m beta*((∑ j, likelihoodWeight (Function.update C ij y) t x j)-
      ∑ j, likelihoodWeight C t x j) := by ring
    _ = _ := by rw [hsum]

/-- Actual denominator sensitivity for one replacement word. -/
theorem abs_likelihoodRatio_update_sub_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    (ij : WordIndex m) (y : Word m) {beta t : ℝ} (hbeta : 0 ≤ beta)
    (ht : 0 < t) (x : Euc m) :
    |likelihoodRatio (Function.update C ij y) beta t x-likelihoodRatio C beta t x| ≤
      omega m beta*(likelihoodWeight C t x ij+
        likelihoodWeight (Function.update C ij y) t x ij) := by
  have hω : 0 ≤ omega m beta := by unfold omega; positivity
  rw [likelihoodRatio_update_sub, abs_mul, abs_of_nonneg hω]
  apply mul_le_mul_of_nonneg_left ?_ hω
  have hw := likelihoodWeight_nonneg hm C ht x ij
  have hw' := likelihoodWeight_nonneg hm (Function.update C ij y) ht x ij
  rw [abs_le]
  constructor <;> linarith

/-- The actual scaled loss integrands satisfy the source's perspective bound. -/
theorem abs_scaled_lossIntegrand_update_sub_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    (ij : WordIndex m) (y : Word m) {beta K t0 t : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2) (ht0 : 0 < t0) (ht : 0 < t)
    (x : Euc m) :
    |(omega m beta)^2/(t+t0)*lossIntegrand (Function.update C ij y) beta K t x-
      (omega m beta)^2/(t+t0)*lossIntegrand C beta K t x| ≤
      (3*omega m beta*(6*Real.sqrt m)^2/(t+t0)) *
        (referenceDensity m t x*likelihoodWeight C t x ij+
          referenceDensity m t x*likelihoodWeight (Function.update C ij y) t x ij) := by
  let C' := Function.update C ij y
  have hω : 0 ≤ omega m beta := by unfold omega; positivity
  have hΛ (D : Book m) : 0 < likelihoodRatio D beta t x :=
    lt_of_lt_of_le (by norm_num) (half_le_likelihoodRatio hm D hbeta hbeta' ht x)
  have hp := abs_scaled_loss_integrand_sub_le (hΛ C') (hΛ C)
    (by positivity : 0 ≤ 6*Real.sqrt (m : ℝ)) hω (by positivity : 0 < t+t0)
    (omega_norm_removedNumerator_le hm C' hbeta hbeta' ht K x)
    (omega_norm_removedNumerator_le hm C hbeta hbeta' ht K x)
    (norm_removedNumerator_update_sub_le hm C ij y ht K x)
    (abs_likelihoodRatio_update_sub_le hm C ij y hbeta ht x)
  have hg := referenceDensity_pos hm ht x
  calc
    _ = |referenceDensity m t x *
        ((omega m beta)^2*‖removedNumerator C' K t x‖^2/
            ((t+t0)*likelihoodRatio C' beta t x)-
          (omega m beta)^2*‖removedNumerator C K t x‖^2/
            ((t+t0)*likelihoodRatio C beta t x))| := by
      congr 1
      dsimp [lossIntegrand, C']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = referenceDensity m t x * |(omega m beta)^2*‖removedNumerator C' K t x‖^2/
            ((t+t0)*likelihoodRatio C' beta t x)-
          (omega m beta)^2*‖removedNumerator C K t x‖^2/
            ((t+t0)*likelihoodRatio C beta t x)| := by
      rw [abs_mul, abs_of_pos hg]
    _ ≤ referenceDensity m t x *
        (3*omega m beta*(6*Real.sqrt m)^2*
          (likelihoodWeight C t x ij+likelihoodWeight C' t x ij)/(t+t0)) :=
      mul_le_mul_of_nonneg_left hp hg.le
    _ = _ := by dsimp [C']; ring

/-- Integrate the actual one-word estimate before weakening the time denominator. -/
theorem abs_loss_update_sub_le_precise {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    (ij : WordIndex m) (y : Word m) {beta K t0 t : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K)
    (ht0 : 0 < t0) (ht : 0 < t) :
    |loss (Function.update C ij y) beta K t0 t-loss C beta K t0 t| ≤
      216*beta/((t+t0)*(cloudSize m ij.1 : ℝ)) := by
  let C' := Function.update C ij y
  let a := (omega m beta)^2/(t+t0)
  let D := 3*omega m beta*(6*Real.sqrt m)^2/(t+t0)
  have hi := integrable_lossIntegrand hm C hbeta hbeta' hK ht
  have hi' := integrable_lossIntegrand hm C' hbeta hbeta' hK ht
  have hdiff : Integrable (fun x => a*lossIntegrand C' beta K t x-
      a*lossIntegrand C beta K t x) volume := (hi'.const_mul a).sub (hi.const_mul a)
  have hw := integrable_referenceDensity_mul_likelihoodWeight hm C ht ij
  have hw' := integrable_referenceDensity_mul_likelihoodWeight hm C' ht ij
  have he : loss C' beta K t0 t-loss C beta K t0 t =
      ∫ x, a*lossIntegrand C' beta K t x-a*lossIntegrand C beta K t x ∂volume := by
    rw [integral_sub (hi'.const_mul a) (hi.const_mul a), integral_const_mul, integral_const_mul]
    rfl
  rw [he]
  apply abs_integral_le_integral_abs.trans
  have hbound := integral_mono hdiff.abs ((hw.add hw').const_mul D)
    (fun x => abs_scaled_lossIntegrand_update_sub_le hm C ij y hbeta hbeta' ht0 ht x)
  apply hbound.trans_eq
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hw hw',
    integral_referenceDensity_mul_likelihoodWeight hm C ht ij,
    integral_referenceDensity_mul_likelihoodWeight hm C' ht ij]
  have hR : (6*Real.sqrt (m : ℝ))^2 = 36*(m : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    norm_num
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  dsimp [D]
  rw [hR, omega]
  field_simp [hm0]
  ring

/-- The source's uniform positive-time sensitivity, with explicit fixed `t0`. -/
theorem abs_loss_update_sub_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    (ij : WordIndex m) (y : Word m) {beta K t0 t : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K)
    (ht0 : 0 < t0) (ht : 0 < t) :
    |loss (Function.update C ij y) beta K t0 t-loss C beta K t0 t| ≤
      216*beta/(t0*(cloudSize m ij.1 : ℝ)) := by
  apply (abs_loss_update_sub_le_precise hm C ij y hbeta hbeta' hK ht0 ht).trans
  have hn : (0 : ℝ) < cloudSize m ij.1 := by exact_mod_cast cloudSize_pos m ij.1
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos ht0 hn)
  nlinarith

/-- Variance half of `lem:dense-loss` for the literal constructed physical loss
and actual independent ball-valued codebook law. -/
theorem variance_loss_le {m : ℕ} (hm : 1 ≤ m)
    {beta K t0 t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 0 < K) (ht0 : 0 < t0) (ht : 0 < t) :
    variance (fun C : Book m => loss C beta K t0 t) (bookLaw m) ≤
      (216/t0)^2*beta^2/(2 : ℝ)^m := by
  have := isProbabilityMeasure_wordLaw hm
  let B := (omega m beta)^2/(t+t0) *
    (2*(Fintype.card (WordIndex m)*(2*K)*(6*Real.sqrt m))^2)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB (C : Book m) : |loss C beta K t0 t| ≤ B := by
    rw [abs_of_nonneg (loss_nonneg hm C hbeta hbeta' K ht0 ht)]
    exact loss_le_uniform hm C hbeta hbeta' hK ht0 ht
  have hmeas : Measurable (fun C : Book m => loss C beta K t0 t) :=
    (measurable_loss hm beta K t0).comp (measurable_id.prodMk measurable_const)
  have hreplace (C : Book m) (ij : WordIndex m) (y : Word m) :
      |loss (Function.update C ij y) beta K t0 t-loss C beta K t0 t| ≤
        (216*beta/t0)/(cloudSize m ij.1 : ℝ) := by
    have h := abs_loss_update_sub_le hm C ij y hbeta hbeta' hK ht0 ht
    convert h using 1
    ring
  have h := variance_le_dense_cloud_bound (wordLaw m) m hmeas hB0 hB
    (216*beta/t0) (by positivity) hreplace
  change variance (fun C : Book m => loss C beta K t0 t) (bookLaw m) ≤ _ at h
  apply h.trans_eq
  ring

end DiffusionLower.Dense
