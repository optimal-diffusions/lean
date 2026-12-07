import DiffusionLower.Dense.RevisedConstruction
import DiffusionLower.Dense.PhysicalChannel

/-!
# Revised dense likelihood and actual oracle (4.2)--(4.3)

Density, posterior residual and loss use the ambient dimension d and the
literal maximum variance-one terminal geometry. The family has M distinct
clouds. The time loss denominator is exactly t+1. The field is evaluated
at every strictly positive variance, including queries below the terminal
variance; the junk value at nonpositive times is outside the oracle domain.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense (cloudSize omega cutoff cutoff_le_one cutoff_nonneg
  cutoff_of_le_one cutoff_of_two_le)

def referenceDensity (d : ℕ) (t : ℝ) (x : Euc d) : ℝ :=
  smoothedDensity (Cloud.Revised.reference d) t x

def referenceMean (d : ℕ) (t : ℝ) (x : Euc d) : Euc d :=
  PhysicalChannel.posteriorMean (Cloud.Revised.reference d) t x

def likelihoodWeight {d M : ℕ} (C : Book d M) (t : ℝ) (x : Euc d)
    (ij : WordIndex M) : ℝ :=
  gaussianKernel d t (x - (C ij : Euc d)) /
    ((cloudSize M ij.1 : ℝ) * referenceDensity d t x)

def posteriorResidual {d M : ℕ} (C : Book d M) (t : ℝ) (x : Euc d)
    (ij : WordIndex M) : Euc d :=
  (C ij : Euc d) - referenceMean d t x

def likelihoodRatio {d M : ℕ} (C : Book d M) (beta t : ℝ) (x : Euc d) : ℝ :=
  1 - beta + omega M beta * ∑ ij, likelihoodWeight C t x ij

def fullNumerator {d M : ℕ} (C : Book d M) (t : ℝ) (x : Euc d) : Euc d :=
  ∑ ij, likelihoodWeight C t x ij • posteriorResidual C t x ij

def removedNumerator {d M : ℕ} (C : Book d M) (K t : ℝ) (x : Euc d) : Euc d :=
  ∑ ij, (likelihoodWeight C t x ij * (1 - cutoff (likelihoodWeight C t x ij / K))) •
    posteriorResidual C t x ij

def lossIntegrand {d M : ℕ} (C : Book d M) (beta K t : ℝ) (x : Euc d) : ℝ :=
  referenceDensity d t x * ‖removedNumerator C K t x‖ ^ 2 /
    likelihoodRatio C beta t x

/-- The literal integrated cost in `eq:codebook-score-loss`. -/
def loss {d M : ℕ} (C : Book d M) (beta K t : ℝ) : ℝ :=
  (omega M beta) ^ 2 / (t + 1) * ∫ x, lossIntegrand C beta K t x ∂volume

def budget (d : ℕ) (A0 beta K : ℝ) : ℝ := A0 * beta ^ 2 * K / d

def gate {d M : ℕ} (C : Book d M) (beta K E t : ℝ) : ℝ :=
  1 - cutoff (2 * loss C beta K t / E)

/-- The source's actual score correction; `E` is instantiated by `budget`. -/
def oracle {d M : ℕ} (C : Book d M) (beta K E : ℝ) : Field d := fun t x =>
  if 0 < t then exactScore (prior C beta) t x -
    (gate C beta K E t * omega M beta / (t * likelihoodRatio C beta t x)) •
      removedNumerator C K t x
  else 0

/-- The explicit revealing set, including only positive-variance queries. -/
def revealingSet {d M : ℕ} (C : Book d M) (beta K E : ℝ) : Set (Query d) :=
  {q | 0 < q.1 ∧ ((∃ ij, K < likelihoodWeight C q.1 q.2 ij) ∨
    E / 2 < loss C beta K q.1)}

theorem referenceDensity_pos (hd : 0 < d) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    0 < referenceDensity d t x := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  exact PhysicalChannel.smoothedDensity_pos _ ht x

theorem measurable_referenceDensity (hd : 0 < d) :
    Measurable (fun q : Query d => referenceDensity d q.1 q.2) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  exact PhysicalChannel.measurable_smoothedDensity _

theorem measurable_referenceMean (hd : 0 < d) :
    Measurable (fun q : Query d => referenceMean d q.1 q.2) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  exact PhysicalChannel.measurable_posteriorMean _

theorem measurable_likelihoodWeight {d M : ℕ} (hd : 0 < d) (ij : WordIndex M) :
    Measurable (fun p : Book d M × Query d => likelihoodWeight p.1 p.2.1 p.2.2 ij) := by
  unfold likelihoodWeight
  apply Measurable.div
  · unfold gaussianKernel
    fun_prop
  · exact measurable_const.mul ((measurable_referenceDensity hd).comp measurable_snd)

theorem measurable_posteriorResidual {d M : ℕ} (hd : 0 < d) (ij : WordIndex M) :
    Measurable (fun p : Book d M × Query d => posteriorResidual p.1 p.2.1 p.2.2 ij) := by
  exact (show Measurable (fun p : Book d M × Query d => (p.1 ij : Euc d)) from by fun_prop).sub
    ((measurable_referenceMean hd).comp measurable_snd)

theorem measurable_likelihoodRatio {d M : ℕ} (hd : 0 < d) (beta : ℝ) :
    Measurable (fun p : Book d M × Query d => likelihoodRatio p.1 beta p.2.1 p.2.2) := by
  exact measurable_const.add (measurable_const.mul
    (Finset.measurable_sum _ fun ij _ => measurable_likelihoodWeight hd ij))

theorem measurable_removedNumerator {d M : ℕ} (hd : 0 < d) (K : ℝ) :
    Measurable (fun p : Book d M × Query d => removedNumerator p.1 K p.2.1 p.2.2) := by
  apply Finset.measurable_sum
  intro ij _
  exact ((measurable_likelihoodWeight hd ij).mul
    (measurable_const.sub (contDiff_cutoff.continuous.measurable.comp
      ((measurable_likelihoodWeight hd ij).div_const K)))).smul
    (measurable_posteriorResidual hd ij)

theorem measurable_lossIntegrand {d M : ℕ} (hd : 0 < d) (beta K : ℝ) :
    Measurable (fun p : Book d M × Query d => lossIntegrand p.1 beta K p.2.1 p.2.2) := by
  exact (((measurable_referenceDensity hd).comp measurable_snd).mul
    ((measurable_removedNumerator hd K).norm.pow_const 2)).div
    (measurable_likelihoodRatio hd beta)

theorem measurable_loss {d M : ℕ} (hd : 0 < d) (beta K : ℝ) :
    Measurable (fun p : Book d M × ℝ => loss p.1 beta K p.2) := by
  have hf := (measurable_lossIntegrand hd beta K).comp
    (show Measurable (fun p : (Book d M × ℝ) × Euc d => (p.1.1, (p.1.2, p.2))) from by
      fun_prop)
  exact (measurable_const.div (measurable_snd.add_const 1)).mul
    (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Euc d)))).measurable

theorem likelihoodWeight_nonneg {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {t : ℝ} (ht : 0 < t) (x : Euc d) (ij : WordIndex M) :
    0 ≤ likelihoodWeight C t x ij := by
  unfold likelihoodWeight
  exact div_nonneg (gaussianKernel_pos ht _).le
    (mul_nonneg (Nat.cast_nonneg _) (referenceDensity_pos hd ht x).le)

theorem one_sub_beta_le_likelihoodRatio {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (ht : 0 < t) (x : Euc d) :
    1 - beta ≤ likelihoodRatio C beta t x := by
  unfold likelihoodRatio omega
  have hs : 0 ≤ ∑ ij, likelihoodWeight C t x ij :=
    Finset.sum_nonneg fun ij _ => likelihoodWeight_nonneg hd C ht x ij
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hbeta (Nat.cast_nonneg _)) hs)

theorem half_le_likelihoodRatio {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (ht : 0 < t) (x : Euc d) : 1 / 2 ≤ likelihoodRatio C beta t x := by
  linarith [one_sub_beta_le_likelihoodRatio hd C hbeta ht x]

theorem norm_referenceMean_le (hd : 0 < d) (t : ℝ) (x : Euc d) :
    ‖referenceMean d t x‖ ≤ Real.sqrt d := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  exact PhysicalChannel.norm_posteriorMean_le _ _ _ (Cloud.Revised.ae_norm_reference_le d)

theorem norm_posteriorResidual_le {d M : ℕ} (hd : 0 < d) (C : Book d M)
    (t : ℝ) (x : Euc d) (ij : WordIndex M) :
    ‖posteriorResidual C t x ij‖ ≤ 2 * Real.sqrt d := by
  exact (norm_sub_le _ _).trans (by
    have := Cloud.Revised.norm_word (C ij)
    have := norm_referenceMean_le hd t x
    dsimp [posteriorResidual, referenceMean] at *
    linarith)

end
end DiffusionLower.Dense.Revised
