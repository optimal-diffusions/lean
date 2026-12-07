import DiffusionLower.Dense.Construction
import DiffusionLower.Dense.PhysicalChannel

/-!
# The actual deterministic dense oracle

Source: `main_lower.tex`, `constr:dense-oracle`. The loss is a genuine
Lebesgue integral. No expected-loss or visibility estimate is built into the
definition of this fixed field.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace DiffusionLower.Dense
noncomputable section

def referenceDensity (m : ℕ) (t : ℝ) (x : Euc m) : ℝ :=
  smoothedDensity (Cloud.reference m) t x

def referenceMean (m : ℕ) (t : ℝ) (x : Euc m) : Euc m :=
  PhysicalChannel.posteriorMean (Cloud.reference m) t x

def likelihoodWeight {m : ℕ} (C : Book m) (t : ℝ) (x : Euc m)
    (ij : WordIndex m) : ℝ :=
  gaussianKernel m t (x - (C ij : Euc m)) /
    ((cloudSize m ij.1 : ℝ) * referenceDensity m t x)

def posteriorResidual {m : ℕ} (C : Book m) (t : ℝ) (x : Euc m)
    (ij : WordIndex m) : Euc m :=
  (C ij : Euc m) - referenceMean m t x

def likelihoodRatio {m : ℕ} (C : Book m) (beta t : ℝ) (x : Euc m) : ℝ :=
  1 - beta + omega m beta * ∑ ij, likelihoodWeight C t x ij

def fullNumerator {m : ℕ} (C : Book m) (t : ℝ) (x : Euc m) : Euc m :=
  ∑ ij, likelihoodWeight C t x ij • posteriorResidual C t x ij

def removedNumerator {m : ℕ} (C : Book m) (K t : ℝ) (x : Euc m) : Euc m :=
  ∑ ij, (likelihoodWeight C t x ij * (1 - cutoff (likelihoodWeight C t x ij / K))) •
    posteriorResidual C t x ij

def lossIntegrand {m : ℕ} (C : Book m) (beta K t : ℝ) (x : Euc m) : ℝ :=
  referenceDensity m t x * ‖removedNumerator C K t x‖ ^ 2 /
    likelihoodRatio C beta t x

/-- The literal integrated cost in `eq:codebook-score-loss`. -/
def loss {m : ℕ} (C : Book m) (beta K t0 t : ℝ) : ℝ :=
  (omega m beta) ^ 2 / (t + t0) * ∫ x, lossIntegrand C beta K t x ∂volume

def budget (m : ℕ) (A0 beta K : ℝ) : ℝ := A0 * beta ^ 2 * K / m

def gate {m : ℕ} (C : Book m) (beta K t0 E t : ℝ) : ℝ :=
  1 - cutoff (2 * loss C beta K t0 t / E)

/-- The source's actual score correction; `E` is instantiated by `budget`. -/
def oracle {m : ℕ} (C : Book m) (beta K t0 E : ℝ) : Field m := fun t x =>
  if 0 < t then exactScore (prior C beta) t x -
    (gate C beta K t0 E t * omega m beta / (t * likelihoodRatio C beta t x)) •
      removedNumerator C K t x
  else 0

/-- The explicit revealing set, including only positive-variance queries. -/
def revealingSet {m : ℕ} (C : Book m) (beta K t0 E : ℝ) : Set (Query m) :=
  {q | 0 < q.1 ∧ ((∃ ij, K < likelihoodWeight C q.1 q.2 ij) ∨
    E / 2 < loss C beta K t0 q.1)}

theorem referenceDensity_pos (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    0 < referenceDensity m t x := by
  have := Cloud.isProbabilityMeasure_reference hm
  exact PhysicalChannel.smoothedDensity_pos _ ht x

theorem smoothedDensity_prior {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) (ht : 0 < t) (x : Euc m) :
    smoothedDensity (prior C beta) t x =
      likelihoodRatio C beta t x * referenceDensity m t x := by
  have := Cloud.isProbabilityMeasure_reference hm
  rw [smoothedDensity, integral_prior C hbeta hbeta' _
    (PhysicalChannel.integrable_gaussianKernel _ ht x)]
  change (1 - beta) * referenceDensity m t x +
    ∑ ij, atomWeight m beta ij * gaussianKernel m t (x - (C ij : Euc m)) = _
  unfold likelihoodRatio
  rw [add_mul, mul_assoc, Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  unfold atomWeight likelihoodWeight
  have hn : (cloudSize m ij.1 : ℝ) ≠ 0 := by exact_mod_cast (cloudSize_pos m ij.1).ne'
  field_simp [hn, (referenceDensity_pos hm ht x).ne']

theorem smoothed_prior_eq_withDensity {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) (ht : 0 < t) :
    smoothed (prior C beta) t = volume.withDensity (fun x => ENNReal.ofReal
      (likelihoodRatio C beta t x * referenceDensity m t x)) := by
  have := isProbabilityMeasure_prior hm C hbeta hbeta'
  rw [PhysicalChannel.smoothed_eq_withDensity _ ht]
  congr 1
  funext x
  rw [smoothedDensity_prior hm C hbeta hbeta' ht x]

theorem measurable_referenceDensity (hm : 1 ≤ m) :
    Measurable (fun q : Query m => referenceDensity m q.1 q.2) := by
  have := Cloud.isProbabilityMeasure_reference hm
  exact PhysicalChannel.measurable_smoothedDensity _

theorem measurable_referenceMean (hm : 1 ≤ m) :
    Measurable (fun q : Query m => referenceMean m q.1 q.2) := by
  have := Cloud.isProbabilityMeasure_reference hm
  exact PhysicalChannel.measurable_posteriorMean _

theorem measurable_likelihoodWeight {m : ℕ} (hm : 1 ≤ m) (ij : WordIndex m) :
    Measurable (fun p : Book m × Query m => likelihoodWeight p.1 p.2.1 p.2.2 ij) := by
  unfold likelihoodWeight
  apply Measurable.div
  · unfold gaussianKernel
    fun_prop
  · exact measurable_const.mul ((measurable_referenceDensity hm).comp measurable_snd)

theorem measurable_posteriorResidual {m : ℕ} (hm : 1 ≤ m) (ij : WordIndex m) :
    Measurable (fun p : Book m × Query m => posteriorResidual p.1 p.2.1 p.2.2 ij) := by
  exact (show Measurable (fun p : Book m × Query m => (p.1 ij : Euc m)) from by fun_prop).sub
    ((measurable_referenceMean hm).comp measurable_snd)

theorem measurable_likelihoodRatio {m : ℕ} (hm : 1 ≤ m) (beta : ℝ) :
    Measurable (fun p : Book m × Query m => likelihoodRatio p.1 beta p.2.1 p.2.2) := by
  exact measurable_const.add (measurable_const.mul
    (Finset.measurable_sum _ fun ij _ => measurable_likelihoodWeight hm ij))

theorem measurable_removedNumerator {m : ℕ} (hm : 1 ≤ m) (K : ℝ) :
    Measurable (fun p : Book m × Query m => removedNumerator p.1 K p.2.1 p.2.2) := by
  apply Finset.measurable_sum
  intro ij _
  exact ((measurable_likelihoodWeight hm ij).mul
    (measurable_const.sub (contDiff_cutoff.continuous.measurable.comp
      ((measurable_likelihoodWeight hm ij).div_const K)))).smul
    (measurable_posteriorResidual hm ij)

theorem measurable_lossIntegrand {m : ℕ} (hm : 1 ≤ m) (beta K : ℝ) :
    Measurable (fun p : Book m × Query m => lossIntegrand p.1 beta K p.2.1 p.2.2) := by
  exact (((measurable_referenceDensity hm).comp measurable_snd).mul
    ((measurable_removedNumerator hm K).norm.pow_const 2)).div
    (measurable_likelihoodRatio hm beta)

theorem measurable_loss {m : ℕ} (hm : 1 ≤ m) (beta K t0 : ℝ) :
    Measurable (fun p : Book m × ℝ => loss p.1 beta K t0 p.2) := by
  have hf := (measurable_lossIntegrand hm beta K).comp
    (show Measurable (fun p : (Book m × ℝ) × Euc m => (p.1.1, (p.1.2, p.2))) from by
      fun_prop)
  exact (measurable_const.div (measurable_snd.add_const t0)).mul
    (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Euc m)))).measurable

theorem likelihoodWeight_nonneg {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {t : ℝ} (ht : 0 < t) (x : Euc m) (ij : WordIndex m) :
    0 ≤ likelihoodWeight C t x ij := by
  unfold likelihoodWeight
  exact div_nonneg (gaussianKernel_pos ht _).le
    (mul_nonneg (Nat.cast_nonneg _) (referenceDensity_pos hm ht x).le)

theorem one_sub_beta_le_likelihoodRatio {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (ht : 0 < t) (x : Euc m) :
    1 - beta ≤ likelihoodRatio C beta t x := by
  unfold likelihoodRatio omega
  have hs : 0 ≤ ∑ ij, likelihoodWeight C t x ij :=
    Finset.sum_nonneg fun ij _ => likelihoodWeight_nonneg hm C ht x ij
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hbeta (Nat.cast_nonneg _)) hs)

theorem half_le_likelihoodRatio {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (ht : 0 < t) (x : Euc m) : 1 / 2 ≤ likelihoodRatio C beta t x := by
  linarith [one_sub_beta_le_likelihoodRatio hm C hbeta ht x]

theorem norm_referenceMean_le (hm : 1 ≤ m) (t : ℝ) (x : Euc m) :
    ‖referenceMean m t x‖ ≤ 3 * Real.sqrt m := by
  have := Cloud.isProbabilityMeasure_reference hm
  exact PhysicalChannel.norm_posteriorMean_le _ _ _ (ae_norm_reference_le m)

theorem norm_posteriorResidual_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    (t : ℝ) (x : Euc m) (ij : WordIndex m) :
    ‖posteriorResidual C t x ij‖ ≤ 6 * Real.sqrt m := by
  exact (norm_sub_le _ _).trans (by
    have := norm_word (C ij)
    have := norm_referenceMean_le hm t x
    dsimp [posteriorResidual, referenceMean] at *
    linarith)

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

theorem norm_removedNumerator_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    ‖removedNumerator C K t x‖ ≤
      Fintype.card (WordIndex m) * (2 * K) * (6 * Real.sqrt m) := by
  classical
  unfold removedNumerator
  calc
    ‖∑ ij, _‖ ≤ ∑ ij, ‖(likelihoodWeight C t x ij *
        (1 - cutoff (likelihoodWeight C t x ij / K))) • posteriorResidual C t x ij‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ij : WordIndex m, (2 * K) * (6 * Real.sqrt m) := by
      apply Finset.sum_le_sum
      intro ij _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (suppression_nonneg (likelihoodWeight_nonneg hm C ht x ij))]
      exact mul_le_mul (suppression_le_two_mul (likelihoodWeight_nonneg hm C ht x ij) hK)
        (norm_posteriorResidual_le hm C t x ij) (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem lossIntegrand_nonneg {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) (K : ℝ)
    (ht : 0 < t) (x : Euc m) : 0 ≤ lossIntegrand C beta K t x := by
  unfold lossIntegrand
  exact div_nonneg (mul_nonneg (referenceDensity_pos hm ht x).le (sq_nonneg _))
    (le_trans (by norm_num) (half_le_likelihoodRatio hm C hbeta hbeta' ht x))

/-- A finite-book domination bound, used only to justify the defining integrals. -/
theorem lossIntegrand_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    lossIntegrand C beta K t x ≤
      (2 * (Fintype.card (WordIndex m) * (2 * K) * (6 * Real.sqrt m)) ^ 2) *
        referenceDensity m t x := by
  let B : ℝ := Fintype.card (WordIndex m) * (2 * K) * (6 * Real.sqrt m)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnorm := norm_removedNumerator_le hm C hK ht x
  have hL := half_le_likelihoodRatio hm C hbeta hbeta' ht x
  have hLp : 0 < likelihoodRatio C beta t x := lt_of_lt_of_le (by norm_num) hL
  have hs : ‖removedNumerator C K t x‖ ^ 2 ≤ B ^ 2 := by
    dsimp [B]
    exact sq_le_sq₀ (norm_nonneg _) hB |>.mpr hnorm
  have hd : ‖removedNumerator C K t x‖ ^ 2 / likelihoodRatio C beta t x ≤ 2 * B ^ 2 := by
    apply (div_le_iff₀ hLp).mpr
    nlinarith [sq_nonneg B]
  calc
    lossIntegrand C beta K t x = referenceDensity m t x *
        (‖removedNumerator C K t x‖ ^ 2 / likelihoodRatio C beta t x) := by
      unfold lossIntegrand
      ring
    _ ≤ referenceDensity m t x * (2 * B ^ 2) :=
      mul_le_mul_of_nonneg_left hd (referenceDensity_pos hm ht x).le
    _ = _ := by ring

theorem integrable_lossIntegrand {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht : 0 < t) : Integrable (lossIntegrand C beta K t) volume := by
  have := Cloud.isProbabilityMeasure_reference hm
  apply ((PhysicalChannel.integrable_smoothedDensity (Cloud.reference m) ht).const_mul
    (2 * (Fintype.card (WordIndex m) * (2 * K) * (6 * Real.sqrt m)) ^ 2)).mono'
  · exact ((measurable_lossIntegrand hm beta K).comp
      (show Measurable (fun x : Euc m => (C, (t, x))) from by fun_prop)).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (lossIntegrand_nonneg hm C hbeta hbeta' K ht x)]
    exact lossIntegrand_le hm C hbeta hbeta' hK ht x

theorem loss_nonneg {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t0 t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (K : ℝ) (ht0 : 0 < t0) (ht : 0 < t) : 0 ≤ loss C beta K t0 t := by
  unfold loss
  exact mul_nonneg (div_nonneg (sq_nonneg _) (by positivity))
    (integral_nonneg fun x => lossIntegrand_nonneg hm C hbeta hbeta' K ht x)

theorem gate_nonneg {m : ℕ} (C : Book m) (beta K t0 E t : ℝ) :
    0 ≤ gate C beta K t0 E t := sub_nonneg.mpr (cutoff_le_one _)

theorem gate_le_one {m : ℕ} (C : Book m) (beta K t0 E t : ℝ) :
    gate C beta K t0 E t ≤ 1 := by
  unfold gate
  linarith [cutoff_nonneg (2 * loss C beta K t0 t / E)]

theorem gate_sq_mul_loss_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t0 E t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (K : ℝ) (ht0 : 0 < t0) (hE : 0 < E) (ht : 0 < t) :
    (gate C beta K t0 E t) ^ 2 * loss C beta K t0 t ≤ E := by
  have hL := loss_nonneg hm C hbeta hbeta' K ht0 ht
  by_cases h : E ≤ loss C beta K t0 t
  · have hcut : cutoff (2 * loss C beta K t0 t / E) = 1 :=
      cutoff_of_two_le ((le_div_iff₀ hE).mpr (by linarith))
    simp only [gate, hcut, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
    exact hE.le
  · have hg0 := gate_nonneg C beta K t0 E t
    have hg1 := gate_le_one C beta K t0 E t
    have hgs : (gate C beta K t0 E t) ^ 2 ≤ 1 := by nlinarith
    calc
      _ ≤ 1 * loss C beta K t0 t := mul_le_mul_of_nonneg_right hgs hL
      _ ≤ E := by simpa using le_of_not_ge h

theorem weighted_oracle_error {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (K t0 E : ℝ) (ht : 0 < t) (x : Euc m) :
    (likelihoodRatio C beta t x * referenceDensity m t x) *
        ‖oracle C beta K t0 E t x - exactScore (prior C beta) t x‖ ^ 2 =
      ((gate C beta K t0 E t) ^ 2 * (omega m beta) ^ 2 / t ^ 2) *
        lossIntegrand C beta K t x := by
  have hL : likelihoodRatio C beta t x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (half_le_likelihoodRatio hm C hbeta hbeta' ht x))
  have he : oracle C beta K t0 E t x - exactScore (prior C beta) t x =
      -((gate C beta K t0 E t * omega m beta / (t * likelihoodRatio C beta t x)) •
        removedNumerator C K t x) := by
    unfold oracle
    rw [ite_eq_left ht]
    abel
  rw [he, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold lossIntegrand
  field_simp [ht.ne', hL]

theorem integrable_weighted_oracle_error {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht : 0 < t) (t0 E : ℝ) :
    Integrable (fun x => (likelihoodRatio C beta t x * referenceDensity m t x) *
      ‖oracle C beta K t0 E t x - exactScore (prior C beta) t x‖ ^ 2) volume := by
  have hi := (integrable_lossIntegrand hm C hbeta hbeta' hK ht).const_mul
    ((gate C beta K t0 E t) ^ 2 * (omega m beta) ^ 2 / t ^ 2)
  exact hi.congr (Filter.Eventually.of_forall fun x =>
    (weighted_oracle_error hm C hbeta hbeta' K t0 E ht x).symm)

/-- Genuine squared-error integrability under the actual target-noisy law. -/
theorem integrable_oracle_error {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht : 0 < t) (t0 E : ℝ) :
    Integrable (fun x => ‖oracle C beta K t0 E t x - exactScore (prior C beta) t x‖ ^ 2)
      (smoothed (prior C beta) t) := by
  rw [smoothed_prior_eq_withDensity hm C hbeta (by linarith) ht]
  have hD : Measurable (fun x : Euc m => ENNReal.ofReal
      (likelihoodRatio C beta t x * referenceDensity m t x)) :=
    (((measurable_likelihoodRatio hm beta).mul
      ((measurable_referenceDensity hm).comp measurable_snd)).comp
      (show Measurable (fun x : Euc m => (C, (t, x))) from by fun_prop)).ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul' hD
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  convert integrable_weighted_oracle_error hm C hbeta hbeta' hK ht t0 E using 1
  funext x
  rw [ENNReal.toReal_ofReal (mul_nonneg
    (le_trans (by norm_num) (half_le_likelihoodRatio hm C hbeta hbeta' ht x))
    (referenceDensity_pos hm ht x).le), smul_eq_mul]

/-- The exact physical target-noisy energy identity, before applying the gate. -/
theorem oracle_energy_identity {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta K t0 t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht0 : 0 < t0) (ht : 0 < t) (E : ℝ) :
    t * (∫ x, ‖oracle C beta K t0 E t x - exactScore (prior C beta) t x‖ ^ 2
      ∂smoothed (prior C beta) t) =
      (gate C beta K t0 E t) ^ 2 * ((t + t0) / t) * loss C beta K t0 t := by
  have _hi := integrable_oracle_error hm C hbeta hbeta' hK ht t0 E
  have _hw := integrable_weighted_oracle_error hm C hbeta hbeta' hK ht t0 E
  rw [smoothed_prior_eq_withDensity hm C hbeta (by linarith) ht,
    integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [ENNReal.toReal_ofReal (mul_nonneg
      (le_trans (by norm_num) (half_le_likelihoodRatio hm C hbeta hbeta' ht _))
      (referenceDensity_pos hm ht _).le), smul_eq_mul,
      weighted_oracle_error hm C hbeta hbeta' K t0 E ht]
    rw [integral_const_mul]
    unfold loss
    field_simp [ht.ne', (add_pos ht ht0).ne']
  · exact (((measurable_likelihoodRatio hm beta).mul
      ((measurable_referenceDensity hm).comp measurable_snd)).comp
      (show Measurable (fun x : Euc m => (C, (t, x))) from by fun_prop)).ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- The outer cutoff enforces the source's error budget for every book. -/
theorem oracle_energy_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta K t0 t E : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht0 : 0 < t0) (htt0 : t0 ≤ t) (hE : 0 < E) :
    t * (∫ x, ‖oracle C beta K t0 E t x - exactScore (prior C beta) t x‖ ^ 2
      ∂smoothed (prior C beta) t) ≤ 2 * E := by
  have ht : 0 < t := lt_of_lt_of_le ht0 htt0
  rw [oracle_energy_identity hm C hbeta hbeta' hK ht0 ht E]
  have hL := loss_nonneg hm C hbeta hbeta' K ht0 ht
  have hg := gate_sq_mul_loss_le hm C hbeta hbeta' K ht0 hE ht
  have hr : (t + t0) / t ≤ 2 := (div_le_iff₀ ht).mpr (by linarith)
  calc
    _ = ((gate C beta K t0 E t) ^ 2 * loss C beta K t0 t) * ((t + t0) / t) := by ring
    _ ≤ E * 2 := mul_le_mul hg hr (by positivity) hE.le
    _ = 2 * E := by ring

theorem integrable_gaussianKernel_smul_id {m : ℕ} (μ : Measure (Euc m))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    Integrable (fun y => gaussianKernel m t (x - y) • y) μ := by
  change Integrable ((fun y => gaussianKernel m t (x - y)) • id) μ
  apply (hμ.integrable (by norm_num)).bdd_smul (PhysicalChannel.densityConstant m t)
    (by unfold gaussianKernel; fun_prop)
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_of_pos (gaussianKernel_pos ht _),
    PhysicalChannel.gaussianKernel_eq_quadratic ht]
  exact mul_le_of_le_one_right (PhysicalChannel.densityConstant_pos ht).le
    (SqrtDiffusion.Channel.quadraticWeight_le_one _ _ _)

/-- The actual posterior first moment written as a normalized physical integral. -/
theorem posteriorMean_eq_weighted_integral {m : ℕ} (μ : Measure (Euc m))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    PhysicalChannel.posteriorMean μ t x = (smoothedDensity μ t x)⁻¹ •
      ∫ y, gaussianKernel m t (x - y) • y ∂μ := by
  have _hi := integrable_gaussianKernel_smul_id μ hμ ht x
  rw [PhysicalChannel.posteriorMean, PhysicalChannel.posterior_eq_withDensity μ ht x,
    integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [ENNReal.toReal_ofReal (div_nonneg (gaussianKernel_pos ht _).le
      (PhysicalChannel.smoothedDensity_pos μ ht x).le), div_eq_inv_mul, mul_smul]
    exact integral_smul _ _
  · unfold gaussianKernel smoothedDensity
    fun_prop
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem posteriorMean_prior {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (ht : 0 < t) (x : Euc m) :
    PhysicalChannel.posteriorMean (prior C beta) t x = referenceMean m t x +
      (omega m beta / likelihoodRatio C beta t x) • fullNumerator C t x := by
  have hr := Cloud.isProbabilityMeasure_reference hm
  have hp := isProbabilityMeasure_prior hm C hbeta (by linarith)
  have hg := referenceDensity_pos hm ht x
  have hL : 0 < likelihoodRatio C beta t x :=
    lt_of_lt_of_le (by norm_num) (half_le_likelihoodRatio hm C hbeta hbeta' ht x)
  have href : (∫ y, gaussianKernel m t (x - y) • y ∂Cloud.reference m) =
      referenceDensity m t x • referenceMean m t x := by
    rw [referenceMean, posteriorMean_eq_weighted_integral _ (memLp_id_reference hm) ht]
    rw [smul_smul]
    change _ = (referenceDensity m t x * (referenceDensity m t x)⁻¹) • _
    rw [mul_inv_cancel₀ hg.ne', one_smul]
  rw [posteriorMean_eq_weighted_integral _ (memLp_id_prior hm C hbeta (by linarith)) ht,
    integral_prior C hbeta (by linarith) _
      (integrable_gaussianKernel_smul_id _ (memLp_id_reference hm) ht x), href,
    smoothedDensity_prior hm C hbeta (by linarith) ht x]
  have hweight (ij : WordIndex m) : atomWeight m beta ij *
      gaussianKernel m t (x - (C ij : Euc m)) =
      omega m beta * referenceDensity m t x * likelihoodWeight C t x ij := by
    unfold atomWeight likelihoodWeight
    have hn : (cloudSize m ij.1 : ℝ) ≠ 0 := by exact_mod_cast (cloudSize_pos m ij.1).ne'
    field_simp [hn, hg.ne']
  simp only [smul_smul, hweight]
  have hword (ij : WordIndex m) : (C ij : Euc m) =
      posteriorResidual C t x ij + referenceMean m t x := by
    unfold posteriorResidual
    abel
  simp_rw [hword, smul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  have hsum : (∑ ij, omega m beta * referenceDensity m t x * likelihoodWeight C t x ij) =
      omega m beta * referenceDensity m t x * ∑ ij, likelihoodWeight C t x ij := by
    rw [Finset.mul_sum]
  rw [hsum]
  have hv : (∑ ij, (omega m beta * referenceDensity m t x * likelihoodWeight C t x ij) •
      posteriorResidual C t x ij) =
      (omega m beta * referenceDensity m t x) • fullNumerator C t x := by
    simp only [fullNumerator, Finset.smul_sum, smul_smul]
  rw [hv]
  have hcoef : (1 - beta) * referenceDensity m t x +
      omega m beta * referenceDensity m t x * ∑ ij, likelihoodWeight C t x ij =
      likelihoodRatio C beta t x * referenceDensity m t x := by
    unfold likelihoodRatio
    ring
  rw [add_comm ((omega m beta * referenceDensity m t x) • fullNumerator C t x),
    ← smul_add, ← add_assoc, ← add_smul, hcoef, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ (mul_pos hL hg).ne', one_smul]
  congr 1
  field_simp [hL.ne', hg.ne']

/-- The source's score decomposition for the literal target and reference scores. -/
theorem exactScore_prior {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (ht : 0 < t) (x : Euc m) :
    exactScore (prior C beta) t x = exactScore (Cloud.reference m) t x +
      (omega m beta / (t * likelihoodRatio C beta t x)) • fullNumerator C t x := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := isProbabilityMeasure_prior hm C hbeta (by linarith)
  rw [PhysicalChannel.exactScore_eq _ (memLp_id_prior hm C hbeta (by linarith)) ht,
    PhysicalChannel.exactScore_eq _ (memLp_id_reference hm) ht,
    posteriorMean_prior hm C hbeta hbeta' ht x]
  rw [add_sub_right_comm, smul_add, smul_smul]
  have hc : t⁻¹ * (omega m beta / likelihoodRatio C beta t x) =
      omega m beta / (t * likelihoodRatio C beta t x) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hc]
  rfl

theorem measurable_fullNumerator {m : ℕ} (hm : 1 ≤ m) :
    Measurable (fun p : Book m × Query m => fullNumerator p.1 p.2.1 p.2.2) := by
  exact Finset.measurable_sum _ fun ij _ =>
    (measurable_likelihoodWeight hm ij).smul (measurable_posteriorResidual hm ij)

theorem measurable_gate {m : ℕ} (hm : 1 ≤ m) (beta K t0 E : ℝ) :
    Measurable (fun p : Book m × ℝ => gate p.1 beta K t0 E p.2) := by
  exact measurable_const.sub (contDiff_cutoff.continuous.measurable.comp
    ((measurable_const.mul (measurable_loss hm beta K t0)).div_const E))

/-- Joint Borel measurability in every private word, variance, and query point. -/
theorem measurable_oracle {m : ℕ} (hm : 1 ≤ m) {beta : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) (K t0 E : ℝ) :
    Measurable (fun p : Book m × Query m => oracle p.1 beta K t0 E p.2.1 p.2.2) := by
  have ht : Measurable (fun p : Book m × Query m => p.2.1) := measurable_fst.comp measurable_snd
  have hx : Measurable (fun p : Book m × Query m => p.2.2) := measurable_snd.comp measurable_snd
  have hmap : Measurable (fun p : Book m × Query m => (p.1, p.2.1)) :=
    measurable_fst.prodMk ht
  have hg := Measurable.comp (g := fun p : Book m × ℝ => gate p.1 beta K t0 E p.2)
    (f := fun p : Book m × Query m => (p.1, p.2.1)) (measurable_gate hm beta K t0 E) hmap
  have hden := ht.mul (measurable_likelihoodRatio hm beta)
  have hs := ht.inv.smul (((measurable_referenceMean hm).comp measurable_snd).sub hx)
  have hfull : Measurable (fun p : Book m × Query m =>
      (omega m beta / (p.2.1 * likelihoodRatio p.1 beta p.2.1 p.2.2)) •
        fullNumerator p.1 p.2.1 p.2.2) :=
    (measurable_const.div hden).smul (measurable_fullNumerator hm)
  have hrem : Measurable (fun p : Book m × Query m =>
      (gate p.1 beta K t0 E p.2.1 * omega m beta /
        (p.2.1 * likelihoodRatio p.1 beta p.2.1 p.2.2)) •
        removedNumerator p.1 K p.2.1 p.2.2) :=
    ((hg.mul_const (omega m beta)).div hden).smul (measurable_removedNumerator hm K)
  let f : Book m × Query m → Euc m := fun p => if 0 < p.2.1 then
      p.2.1⁻¹ • (referenceMean m p.2.1 p.2.2 - p.2.2) +
        (omega m beta / (p.2.1 * likelihoodRatio p.1 beta p.2.1 p.2.2)) •
          fullNumerator p.1 p.2.1 p.2.2 -
        (gate p.1 beta K t0 E p.2.1 * omega m beta /
          (p.2.1 * likelihoodRatio p.1 beta p.2.1 p.2.2)) •
          removedNumerator p.1 K p.2.1 p.2.2 else 0
  have hi : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const ht)
    ((hs.add hfull).sub hrem) measurable_const
  have heq : (fun p : Book m × Query m => oracle p.1 beta K t0 E p.2.1 p.2.2) = f := by
    funext p
    dsimp only [f]
    unfold oracle
    split_ifs with hp
    · have := Cloud.isProbabilityMeasure_reference hm
      rw [exactScore_prior hm p.1 hbeta hbeta' hp p.2.2,
        PhysicalChannel.exactScore_eq (Cloud.reference m) (memLp_id_reference hm) hp]
      rfl
    · rfl
  rw [heq]
  exact hi

theorem measurableSet_revealingSet {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    (beta K t0 E : ℝ) : MeasurableSet (revealingSet C beta K t0 E) := by
  apply (measurableSet_lt measurable_const measurable_fst).inter
  apply MeasurableSet.union
  · have h : MeasurableSet (⋃ ij : WordIndex m,
        {q : Query m | K < likelihoodWeight C q.1 q.2 ij}) :=
      MeasurableSet.iUnion fun ij => measurableSet_lt measurable_const
        ((measurable_likelihoodWeight hm ij).comp
          (show Measurable (fun q : Query m => (C, q)) from by fun_prop))
    have he : {q : Query m | ∃ ij, K < likelihoodWeight C q.1 q.2 ij} =
        ⋃ ij : WordIndex m, {q : Query m | K < likelihoodWeight C q.1 q.2 ij} := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    change MeasurableSet {q : Query m | ∃ ij, K < likelihoodWeight C q.1 q.2 ij}
    rw [he]
    exact h
  · exact measurableSet_lt measurable_const
      ((measurable_loss hm beta K t0).comp
        (show Measurable (fun q : Query m => (C, q.1)) from by fun_prop))

/-- The revealing event is Borel jointly in the private book and the query. -/
theorem measurableSet_joint_revealingSet {m : ℕ} (hm : 1 ≤ m)
    (beta K t0 E : ℝ) :
    MeasurableSet {p : Book m × Query m | p.2 ∈ revealingSet p.1 beta K t0 E} := by
  have hw : MeasurableSet {p : Book m × Query m |
      ∃ ij, K < likelihoodWeight p.1 p.2.1 p.2.2 ij} := by
    have he : {p : Book m × Query m | ∃ ij, K < likelihoodWeight p.1 p.2.1 p.2.2 ij} =
        ⋃ ij : WordIndex m, {p : Book m × Query m |
          K < likelihoodWeight p.1 p.2.1 p.2.2 ij} := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [he]
    exact MeasurableSet.iUnion fun ij =>
      measurableSet_lt measurable_const (measurable_likelihoodWeight hm ij)
  have hmap : Measurable (fun p : Book m × Query m => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hL := Measurable.comp (g := fun p : Book m × ℝ => loss p.1 beta K t0 p.2)
    (f := fun p : Book m × Query m => (p.1, p.2.1)) (measurable_loss hm beta K t0) hmap
  exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (hw.union (measurableSet_lt measurable_const hL))

/-- Outside the explicit revealing set, the supplied score is the reference score. -/
theorem oracle_eq_reference_of_not_mem {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta K t E : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (hE : 0 < E) (t0 : ℝ) (ht : 0 < t) (x : Euc m)
    (hnot : (t, x) ∉ revealingSet C beta K t0 E) :
    oracle C beta K t0 E t x = exactScore (Cloud.reference m) t x := by
  have hw (ij : WordIndex m) : likelihoodWeight C t x ij ≤ K := by
    by_contra h
    exact hnot ⟨ht, Or.inl ⟨ij, lt_of_not_ge h⟩⟩
  have hL : loss C beta K t0 t ≤ E / 2 := by
    by_contra h
    exact hnot ⟨ht, Or.inr (lt_of_not_ge h)⟩
  have hg : gate C beta K t0 E t = 1 := by
    unfold gate
    rw [cutoff_of_le_one ((div_le_iff₀ hE).mpr (by linarith))]
    ring
  have hV : removedNumerator C K t x = fullNumerator C t x := by
    apply Finset.sum_congr rfl
    intro ij _
    rw [cutoff_of_le_one ((div_le_iff₀ hK).mpr (by simpa using hw ij))]
    simp
  rw [oracle, ite_eq_left ht, exactScore_prior hm C hbeta hbeta' ht x, hg, hV, one_mul]
  abel

theorem budget_pos (hm : 1 ≤ m) {A0 beta K : ℝ}
    (hA0 : 0 < A0) (hbeta : 0 < beta) (hK : 0 < K) : 0 < budget m A0 beta K := by
  unfold budget
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  exact div_pos (mul_pos (mul_pos hA0 (sq_pos_of_pos hbeta)) hK) hm'

/-- `eq:dense-local-score-guarantee` for the actual named budget. -/
theorem oracle_budget_energy_le {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta K t0 t A0 : ℝ} (hbeta : 0 < beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (ht0 : 0 < t0) (htt0 : t0 ≤ t) (hA0 : 0 < A0) :
    t * (∫ x, ‖oracle C beta K t0 (budget m A0 beta K) t x -
        exactScore (prior C beta) t x‖ ^ 2 ∂smoothed (prior C beta) t) ≤
      2 * budget m A0 beta K :=
  oracle_energy_le hm C hbeta.le hbeta' hK ht0 htt0 (budget_pos hm hA0 hbeta hK)

end
end DiffusionLower.Dense
