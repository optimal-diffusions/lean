import DiffusionLower.Dense.RevisedOracleEnergy
import DiffusionLower.Dense.CloudVariance

/-!
# Revised replacement sensitivity and Efron-Stein for the actual loss

The perspective estimate tracks the d/M factor before imposing d/M=O(1).
The actual variance then uses the independent ball-valued word product and
the original doubling sizes n_i=2^(M+i).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense (cloudSize cloudSize_pos omega cutoff cutoff_le_one cutoff_nonneg
  abs_scaled_loss_integrand_sub_le variance_le_dense_cloud_bound)

theorem referenceDensity_mul_likelihoodWeight {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {t : ℝ} (ht : 0 < t) (x : Euc d) (ij : WordIndex M) :
    referenceDensity d t x * likelihoodWeight C t x ij =
      gaussianKernel d t (x-(C ij : Euc d))/(cloudSize M ij.1 : ℝ) := by
  unfold likelihoodWeight
  field_simp [ne_of_gt (referenceDensity_pos hd ht x)]

/-- The weight is genuinely integrable in the observation variable after
multiplication by the actual reference density. -/
theorem integrable_referenceDensity_mul_likelihoodWeight {d M : ℕ} (hd : 0 < d)
    (C : Book d M) {t : ℝ} (ht : 0 < t) (ij : WordIndex M) :
    Integrable (fun x => referenceDensity d t x * likelihoodWeight C t x ij) volume := by
  simp_rw [referenceDensity_mul_likelihoodWeight hd C ht]
  have hi := (PhysicalChannel.integrable_smoothedDensity (Measure.dirac (C ij : Euc d)) ht).div_const
    (cloudSize M ij.1 : ℝ)
  simpa only [smoothedDensity_dirac] using hi

/-- Both the old and new word weights have this exact observation integral. -/
theorem integral_referenceDensity_mul_likelihoodWeight {d M : ℕ} (hd : 0 < d)
    (C : Book d M) {t : ℝ} (ht : 0 < t) (ij : WordIndex M) :
    (∫ x, referenceDensity d t x * likelihoodWeight C t x ij ∂volume) =
      1/(cloudSize M ij.1 : ℝ) := by
  simp_rw [referenceDensity_mul_likelihoodWeight hd C ht]
  rw [integral_div]
  simpa only [smoothedDensity_dirac] using
    congrArg (fun z : ℝ => z/(cloudSize M ij.1 : ℝ))
      (PhysicalChannel.integral_smoothedDensity (Measure.dirac (C ij : Euc d)) ht)

/-- A global finite bound supplies genuine second moments in the book variable;
it is not the statistical mean-loss bound. -/
theorem loss_le_uniform {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 0 < K) (ht : 0 < t) :
    loss C beta K t ≤ (omega M beta)^2/(t+1) *
      (2*(Fintype.card (WordIndex M)*(2*K)*(2*Real.sqrt d))^2) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  unfold loss
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi := integral_mono (integrable_lossIntegrand hd C hbeta hbeta' hK ht)
    ((PhysicalChannel.integrable_smoothedDensity (Cloud.Revised.reference d) ht).const_mul
      (2*(Fintype.card (WordIndex M)*(2*K)*(2*Real.sqrt d))^2))
    (fun x => lossIntegrand_le hd C hbeta hbeta' hK ht x)
  simpa only [referenceDensity, integral_const_mul,
    PhysicalChannel.integral_smoothedDensity _ ht, mul_one] using hi

/-- Suppression never increases the actual aggregate's weighted-radius bound. -/
theorem norm_removedNumerator_le_weight_sum {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {t : ℝ} (ht : 0 < t) (K : ℝ) (x : Euc d) :
    ‖removedNumerator C K t x‖ ≤
      (2*Real.sqrt d)*∑ ij, likelihoodWeight C t x ij := by
  classical
  unfold removedNumerator
  calc
    _ ≤ ∑ ij, ‖(likelihoodWeight C t x ij*(1-cutoff (likelihoodWeight C t x ij/K))) •
      posteriorResidual C t x ij‖ := norm_sum_le _ _
    _ ≤ ∑ ij, likelihoodWeight C t x ij*(2*Real.sqrt d) := by
      apply Finset.sum_le_sum
      intro ij _
      have hw := likelihoodWeight_nonneg hd C ht x ij
      have hc0 := cutoff_nonneg (likelihoodWeight C t x ij/K)
      have hc1 := cutoff_le_one (likelihoodWeight C t x ij/K)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (suppression_nonneg hw)]
      apply (mul_le_mul_of_nonneg_right (show
        likelihoodWeight C t x ij*(1-cutoff (likelihoodWeight C t x ij/K)) ≤
          likelihoodWeight C t x ij by nlinarith) (norm_nonneg _)).trans
      exact mul_le_mul_of_nonneg_left (norm_posteriorResidual_le hd C t x ij) hw
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The actual aggregate belongs to the positive-denominator perspective cone. -/
theorem omega_norm_removedNumerator_le {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (ht : 0 < t) (K : ℝ) (x : Euc d) :
    omega M beta*‖removedNumerator C K t x‖ ≤
      (2*Real.sqrt d)*likelihoodRatio C beta t x := by
  have hω : 0 ≤ omega M beta := by unfold omega; positivity
  have hnorm := mul_le_mul_of_nonneg_left
    (norm_removedNumerator_le_weight_sum hd C ht K x) hω
  unfold likelihoodRatio
  have hR : 0 ≤ 2*Real.sqrt (d : ℝ) := by positivity
  nlinarith [mul_nonneg hR (show 0 ≤ 1-beta by linarith)]

/-- Only the replaced index contributes to the change of the actual numerator. -/
theorem removedNumerator_update_sub {d M : ℕ} (C : Book d M) (ij : WordIndex M)
    (y : Cloud.Revised.Word d) (K t : ℝ) (x : Euc d) :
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
theorem norm_removedNumerator_update_sub_le {d M : ℕ} (hd : 0 < d) (C : Book d M)
    (ij : WordIndex M) (y : Cloud.Revised.Word d) {t : ℝ} (ht : 0 < t) (K : ℝ) (x : Euc d) :
    ‖removedNumerator (Function.update C ij y) K t x - removedNumerator C K t x‖ ≤
      (2*Real.sqrt d)*(likelihoodWeight C t x ij +
        likelihoodWeight (Function.update C ij y) t x ij) := by
  let C' := Function.update C ij y
  have hterm (D : Book d M) :
      ‖(likelihoodWeight D t x ij*(1-cutoff (likelihoodWeight D t x ij/K))) •
        posteriorResidual D t x ij‖ ≤ likelihoodWeight D t x ij*(2*Real.sqrt d) := by
    have hw := likelihoodWeight_nonneg hd D ht x ij
    have hc0 := cutoff_nonneg (likelihoodWeight D t x ij/K)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (suppression_nonneg hw)]
    apply (mul_le_mul_of_nonneg_right (show
      likelihoodWeight D t x ij*(1-cutoff (likelihoodWeight D t x ij/K)) ≤
        likelihoodWeight D t x ij by nlinarith) (norm_nonneg _)).trans
    exact mul_le_mul_of_nonneg_left (norm_posteriorResidual_le hd D t x ij) hw
  rw [removedNumerator_update_sub]
  apply (norm_sub_le _ _).trans
  have h1 := hterm C'
  have h2 := hterm C
  dsimp [C'] at h1
  nlinarith

/-- Only one actual weight changes in the denominator's finite sum. -/
theorem likelihoodRatio_update_sub {d M : ℕ} (C : Book d M) (ij : WordIndex M)
    (y : Cloud.Revised.Word d) (beta t : ℝ) (x : Euc d) :
    likelihoodRatio (Function.update C ij y) beta t x - likelihoodRatio C beta t x =
      omega M beta*(likelihoodWeight (Function.update C ij y) t x ij-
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
    _ = omega M beta*((∑ j, likelihoodWeight (Function.update C ij y) t x j)-
      ∑ j, likelihoodWeight C t x j) := by ring
    _ = _ := by rw [hsum]

/-- Actual denominator sensitivity for one replacement word. -/
theorem abs_likelihoodRatio_update_sub_le {d M : ℕ} (hd : 0 < d) (C : Book d M)
    (ij : WordIndex M) (y : Cloud.Revised.Word d) {beta t : ℝ} (hbeta : 0 ≤ beta)
    (ht : 0 < t) (x : Euc d) :
    |likelihoodRatio (Function.update C ij y) beta t x-likelihoodRatio C beta t x| ≤
      omega M beta*(likelihoodWeight C t x ij+
        likelihoodWeight (Function.update C ij y) t x ij) := by
  have hω : 0 ≤ omega M beta := by unfold omega; positivity
  rw [likelihoodRatio_update_sub, abs_mul, abs_of_nonneg hω]
  apply mul_le_mul_of_nonneg_left ?_ hω
  have hw := likelihoodWeight_nonneg hd C ht x ij
  have hw' := likelihoodWeight_nonneg hd (Function.update C ij y) ht x ij
  rw [abs_le]
  constructor <;> linarith

/-- The actual scaled loss integrands satisfy the source's perspective bound. -/
theorem abs_scaled_lossIntegrand_update_sub_le {d M : ℕ} (hd : 0 < d) (C : Book d M)
    (ij : WordIndex M) (y : Cloud.Revised.Word d) {beta K t : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2) (ht : 0 < t)
    (x : Euc d) :
    |(omega M beta)^2/(t+1)*lossIntegrand (Function.update C ij y) beta K t x-
      (omega M beta)^2/(t+1)*lossIntegrand C beta K t x| ≤
      (3*omega M beta*(2*Real.sqrt d)^2/(t+1)) *
        (referenceDensity d t x*likelihoodWeight C t x ij+
          referenceDensity d t x*likelihoodWeight (Function.update C ij y) t x ij) := by
  let C' := Function.update C ij y
  have hω : 0 ≤ omega M beta := by unfold omega; positivity
  have hΛ (D : Book d M) : 0 < likelihoodRatio D beta t x :=
    lt_of_lt_of_le (by norm_num) (half_le_likelihoodRatio hd D hbeta hbeta' ht x)
  have hp := abs_scaled_loss_integrand_sub_le (hΛ C') (hΛ C)
    (by positivity : 0 ≤ 2*Real.sqrt (d : ℝ)) hω (by positivity : 0 < t+1)
    (omega_norm_removedNumerator_le hd C' hbeta hbeta' ht K x)
    (omega_norm_removedNumerator_le hd C hbeta hbeta' ht K x)
    (norm_removedNumerator_update_sub_le hd C ij y ht K x)
    (abs_likelihoodRatio_update_sub_le hd C ij y hbeta ht x)
  have hg := referenceDensity_pos hd ht x
  calc
    _ = |referenceDensity d t x *
        ((omega M beta)^2*‖removedNumerator C' K t x‖^2/
            ((t+1)*likelihoodRatio C' beta t x)-
          (omega M beta)^2*‖removedNumerator C K t x‖^2/
            ((t+1)*likelihoodRatio C beta t x))| := by
      congr 1
      dsimp [lossIntegrand, C']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = referenceDensity d t x * |(omega M beta)^2*‖removedNumerator C' K t x‖^2/
            ((t+1)*likelihoodRatio C' beta t x)-
          (omega M beta)^2*‖removedNumerator C K t x‖^2/
            ((t+1)*likelihoodRatio C beta t x)| := by
      rw [abs_mul, abs_of_pos hg]
    _ ≤ referenceDensity d t x *
        (3*omega M beta*(2*Real.sqrt d)^2*
          (likelihoodWeight C t x ij+likelihoodWeight C' t x ij)/(t+1)) :=
      mul_le_mul_of_nonneg_left hp hg.le
    _ = _ := by dsimp [C']; ring

/-- Integrate the actual one-word estimate before weakening the time denominator. -/
theorem abs_loss_update_sub_le_precise {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    (ij : WordIndex M) (y : Cloud.Revised.Word d) {beta K t : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K)
    (ht : 0 < t) :
    |loss (Function.update C ij y) beta K t-loss C beta K t| ≤
      (24*(d : ℝ)/M)*beta/((t+1)*(cloudSize M ij.1 : ℝ)) := by
  let C' := Function.update C ij y
  let a := (omega M beta)^2/(t+1)
  let D := 3*omega M beta*(2*Real.sqrt d)^2/(t+1)
  have hi := integrable_lossIntegrand hd C hbeta hbeta' hK ht
  have hi' := integrable_lossIntegrand hd C' hbeta hbeta' hK ht
  have hdiff : Integrable (fun x => a*lossIntegrand C' beta K t x-
      a*lossIntegrand C beta K t x) volume := (hi'.const_mul a).sub (hi.const_mul a)
  have hw := integrable_referenceDensity_mul_likelihoodWeight hd C ht ij
  have hw' := integrable_referenceDensity_mul_likelihoodWeight hd C' ht ij
  have he : loss C' beta K t-loss C beta K t =
      ∫ x, a*lossIntegrand C' beta K t x-a*lossIntegrand C beta K t x ∂volume := by
    rw [integral_sub (hi'.const_mul a) (hi.const_mul a), integral_const_mul, integral_const_mul]
    rfl
  rw [he]
  apply abs_integral_le_integral_abs.trans
  have hbound := integral_mono hdiff.abs ((hw.add hw').const_mul D)
    (fun x => abs_scaled_lossIntegrand_update_sub_le hd C ij y hbeta hbeta' ht x)
  apply hbound.trans_eq
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hw hw',
    integral_referenceDensity_mul_likelihoodWeight hd C ht ij,
    integral_referenceDensity_mul_likelihoodWeight hd C' ht ij]
  have hR : (2*Real.sqrt (d : ℝ))^2 = 4*(d : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    norm_num
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  dsimp [D]
  rw [hR, omega]
  field_simp [hM0]
  ring

/-- The source's uniform positive-time sensitivity, with explicit fixed `t0`. -/
theorem abs_loss_update_sub_le {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    (ij : WordIndex M) (y : Cloud.Revised.Word d) {beta K t : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K)
    (ht : 0 < t) :
    |loss (Function.update C ij y) beta K t-loss C beta K t| ≤
      (24*(d : ℝ)/M)*beta/(1*(cloudSize M ij.1 : ℝ)) := by
  apply (abs_loss_update_sub_le_precise hd hM C ij y hbeta hbeta' hK ht).trans
  have hn : (0 : ℝ) < cloudSize M ij.1 := by exact_mod_cast cloudSize_pos M ij.1
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos zero_lt_one hn)
  nlinarith

/-- Variance half of `lem:dense-loss` for the literal constructed physical loss
and actual independent ball-valued codebook law. -/
theorem variance_loss_le {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 0 < K) (ht : 0 < t) :
    variance (fun C : Book d M => loss C beta K t) (bookLaw d M) ≤
      (24*(d : ℝ)/M)^2*beta^2/(2 : ℝ)^M := by
  let _ := Cloud.Revised.isProbabilityMeasure_wordLaw hd
  let B := (omega M beta)^2/(t+1) *
    (2*(Fintype.card (WordIndex M)*(2*K)*(2*Real.sqrt d))^2)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB (C : Book d M) : |loss C beta K t| ≤ B := by
    rw [abs_of_nonneg (loss_nonneg hd C hbeta hbeta' K ht)]
    exact loss_le_uniform hd C hbeta hbeta' hK ht
  have hmeas : Measurable (fun C : Book d M => loss C beta K t) :=
    (measurable_loss hd beta K).comp (measurable_id.prodMk measurable_const)
  have hreplace (C : Book d M) (ij : WordIndex M) (y : Cloud.Revised.Word d) :
      |loss (Function.update C ij y) beta K t-loss C beta K t| ≤
        ((24*(d : ℝ)/M)*beta)/(cloudSize M ij.1 : ℝ) := by
    have h := abs_loss_update_sub_le hd hM C ij y hbeta hbeta' hK ht
    convert h using 1
    ring
  have h := variance_le_dense_cloud_bound (Cloud.Revised.wordLaw d) M hmeas hB0 hB
    ((24*(d : ℝ)/M)*beta) (by positivity) hreplace
  change variance (fun C : Book d M => loss C beta K t) (bookLaw d M) ≤ _ at h
  apply h.trans_eq
  ring

end
end DiffusionLower.Dense.Revised
