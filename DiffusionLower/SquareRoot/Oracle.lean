import DiffusionLower.SquareRoot.Construction
import DiffusionLower.Dense.Input

/-!
# The actual pointwise energy-masked cloud oracle

Source `con:single-cloud-oracle`, `eq:xp-pointwise-oracle`. Finite posterior
formulae prove joint Borel measurability; the exact-score identity is proved
from the shared physical Gaussian channel.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.SquareRoot
noncomputable section

abbrev referenceField := Dense.referenceField
abbrev referenceDensity := Dense.referenceDensity
abbrev referenceMean := Dense.referenceMean

def empiricalNumerator {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) : Euc m :=
  ∑ j : Fin N, (N : ℝ)⁻¹ • (gaussianKernel m t (x - (S j : Euc m)) • (S j : Euc m))

def empiricalMean {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) : Euc m :=
  (smoothedDensity (empiricalPrior S) t x)⁻¹ • empiricalNumerator S t x

def likelihoodRatio {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) : ℝ :=
  smoothedDensity (empiricalPrior S) t x / referenceDensity m t x

/-- At positive variance this is the literal difference of the two exact scores. -/
def scoreDifference {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) : Euc m :=
  t⁻¹ • (empiricalMean S t x - referenceMean m t x)

def energy {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) : ℝ :=
  t * likelihoodRatio S t x * ‖scoreDifference S t x‖^2

def timeMask (t0 t : ℝ) : ℝ := Dense.cutoff (2*t/t0)

def oracle {m N : ℕ} (S : Cloud m N) (t0 esc : ℝ) : Field m := fun t x =>
  if 0 < t then referenceField m t x +
    (timeMask t0 t * Dense.cutoff (4*energy S t x/esc^2)) • scoreDifference S t x
  else 0

def revealingSet {m N : ℕ} (S : Cloud m N) (t0 esc : ℝ) : Set (Query m) :=
  {q | t0/2 < q.1 ∧ esc^2/4 < energy S q.1 q.2}

theorem smoothedDensity_empiricalPrior {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) :
    smoothedDensity (empiricalPrior S) t x =
      ∑ j : Fin N, (N : ℝ)⁻¹ * gaussianKernel m t (x - (S j : Euc m)) := by
  rw [smoothedDensity, integral_empiricalPrior]
  simp only [smul_eq_mul]

theorem empiricalDensity_pos {m N : ℕ} (hN : 0 < N) (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    0 < smoothedDensity (empiricalPrior S) t x := by
  have := isProbabilityMeasure_empiricalPrior hN S
  exact Dense.PhysicalChannel.smoothedDensity_pos _ ht x

theorem likelihoodRatio_pos {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) : 0 < likelihoodRatio S t x := by
  exact div_pos (empiricalDensity_pos hN S ht x) (Dense.referenceDensity_pos hm ht x)

theorem posteriorMean_empiricalPrior {m N : ℕ} (hN : 0 < N) (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    Dense.PhysicalChannel.posteriorMean (empiricalPrior S) t x = empiricalMean S t x := by
  have := isProbabilityMeasure_empiricalPrior hN S
  rw [Dense.posteriorMean_eq_weighted_integral _ (memLp_id_empiricalPrior hN S) ht,
    integral_empiricalPrior]
  rfl

theorem scoreDifference_eq {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    scoreDifference S t x = exactScore (empiricalPrior S) t x -
      exactScore (Cloud.reference m) t x := by
  have := isProbabilityMeasure_empiricalPrior hN S
  have := Cloud.isProbabilityMeasure_reference hm
  rw [Dense.PhysicalChannel.exactScore_eq _ (memLp_id_empiricalPrior hN S) ht,
    Dense.PhysicalChannel.exactScore_eq _ (Dense.memLp_id_reference hm) ht,
    posteriorMean_empiricalPrior hN S ht x]
  change t⁻¹ • (empiricalMean S t x - referenceMean m t x) =
    t⁻¹ • (empiricalMean S t x - x) - t⁻¹ • (referenceMean m t x - x)
  simp only [smul_sub]
  abel

theorem measurable_empiricalDensity (m N : ℕ) :
    Measurable (fun p : Cloud m N × Query m =>
      smoothedDensity (empiricalPrior p.1) p.2.1 p.2.2) := by
  simp_rw [smoothedDensity_empiricalPrior]
  apply Finset.measurable_sum
  intro j _
  unfold gaussianKernel
  fun_prop

theorem measurable_empiricalNumerator (m N : ℕ) :
    Measurable (fun p : Cloud m N × Query m => empiricalNumerator p.1 p.2.1 p.2.2) := by
  apply Finset.measurable_sum
  intro j _
  unfold gaussianKernel
  fun_prop

theorem measurable_empiricalMean (m N : ℕ) :
    Measurable (fun p : Cloud m N × Query m => empiricalMean p.1 p.2.1 p.2.2) :=
  (measurable_empiricalDensity m N).inv.smul (measurable_empiricalNumerator m N)

theorem measurable_likelihoodRatio {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Measurable (fun p : Cloud m N × Query m => likelihoodRatio p.1 p.2.1 p.2.2) :=
  (measurable_empiricalDensity m N).div ((Dense.measurable_referenceDensity hm).comp measurable_snd)

theorem measurable_scoreDifference {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Measurable (fun p : Cloud m N × Query m => scoreDifference p.1 p.2.1 p.2.2) :=
  (measurable_fst.comp measurable_snd).inv.smul
    ((measurable_empiricalMean m N).sub ((Dense.measurable_referenceMean hm).comp measurable_snd))

theorem measurable_energy {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Measurable (fun p : Cloud m N × Query m => energy p.1 p.2.1 p.2.2) :=
  ((measurable_fst.comp measurable_snd).mul (measurable_likelihoodRatio hm N)).mul
    ((measurable_scoreDifference hm N).norm.pow_const 2)

theorem measurable_oracle {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (t0 esc : ℝ) :
    Measurable (fun p : Cloud m N × Query m => oracle p.1 t0 esc p.2.1 p.2.2) := by
  have ht : Measurable (fun p : Cloud m N × Query m => p.2.1) :=
    measurable_fst.comp measurable_snd
  have htime : Measurable (fun p : Cloud m N × Query m => timeMask t0 p.2.1) :=
    Dense.contDiff_cutoff.continuous.measurable.comp ((measurable_const.mul ht).div_const _)
  have hcut : Measurable (fun p : Cloud m N × Query m =>
      Dense.cutoff (4*energy p.1 p.2.1 p.2.2/esc^2)) :=
    Dense.contDiff_cutoff.continuous.measurable.comp
      ((measurable_const.mul (measurable_energy hm N)).div_const _)
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (((Dense.measurable_referenceField hm).comp measurable_snd).add
      ((htime.mul hcut).smul (measurable_scoreDifference hm N))) measurable_const

theorem measurableSet_joint_revealingSet {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (t0 esc : ℝ) :
    MeasurableSet {p : Cloud m N × Query m | p.2 ∈ revealingSet p.1 t0 esc} :=
  (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt measurable_const (measurable_energy hm N))

theorem timeMask_eq_zero {t0 t : ℝ} (ht0 : 0 < t0) (ht : t ≤ t0/2) :
    timeMask t0 t = 0 := by
  apply Dense.cutoff_of_le_one
  exact (div_le_iff₀ ht0).mpr (by linarith)

theorem timeMask_eq_one {t0 t : ℝ} (ht0 : 0 < t0) (ht : t0 ≤ t) :
    timeMask t0 t = 1 := by
  apply Dense.cutoff_of_two_le
  exact (le_div_iff₀ ht0).mpr (by linarith)

/-- Public equality at every query, including nonpositive and inactive variances. -/
theorem oracle_eq_reference_of_not_mem {m N : ℕ} (S : Cloud m N)
    {t0 esc : ℝ} (ht0 : 0 < t0) (hesc : 0 < esc) (q : Query m)
    (hq : q ∉ revealingSet S t0 esc) :
    (oracle S t0 esc).onQueries q = (referenceField m).onQueries q := by
  simp only [Field.onQueries, oracle]
  by_cases ht : 0 < q.1
  · rw [ite_eq_left ht]
    by_cases hinactive : q.1 ≤ t0/2
    · rw [timeMask_eq_zero ht0 hinactive, zero_mul, zero_smul, add_zero]
    · have hH : energy S q.1 q.2 ≤ esc^2/4 := by
        by_contra h
        exact hq ⟨lt_of_not_ge hinactive, lt_of_not_ge h⟩
      have hc : Dense.cutoff (4*energy S q.1 q.2/esc^2) = 0 :=
        Dense.cutoff_of_le_one ((div_le_iff₀ (sq_pos_of_pos hesc)).mpr (by linarith))
      rw [hc, mul_zero, zero_smul, add_zero]
  · simp [referenceField, Dense.referenceField, ht]

end
end DiffusionLower.SquareRoot
