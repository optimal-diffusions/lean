import DiffusionLower.SquareRoot.RevisedConstruction
import DiffusionLower.Cloud.RevisedPosterior
import DiffusionLower.Dense.Oracle

/-! Actual revised sparse-cloud oracle, with the literal mixture correction. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.SquareRoot.Revised

def referenceDensity (m : ℕ) (t : ℝ) (x : Euc m) : ℝ :=
  smoothedDensity (DiffusionLower.Cloud.Revised.reference m) t x

def referenceMean (m : ℕ) (t : ℝ) (x : Euc m) : Euc m :=
  Dense.PhysicalChannel.posteriorMean (DiffusionLower.Cloud.Revised.reference m) t x

def referenceField (m : ℕ) : Field m := fun t x =>
  if 0 < t then t⁻¹ • (referenceMean m t x - x) else 0

theorem referenceField_eq {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    referenceField m t x = exactScore (DiffusionLower.Cloud.Revised.reference m) t x := by
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  unfold referenceField referenceMean
  rw [ite_eq_left ht, Dense.PhysicalChannel.exactScore_eq _
    (DiffusionLower.Cloud.Revised.memLp_reference hm) ht]

theorem measurable_referenceDensity {m : ℕ} (hm : 1 ≤ m) :
    Measurable (fun q : Query m => referenceDensity m q.1 q.2) := by
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  exact Dense.PhysicalChannel.measurable_smoothedDensity _

theorem measurable_referenceMean {m : ℕ} (hm : 1 ≤ m) :
    Measurable (fun q : Query m => referenceMean m q.1 q.2) := by
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  exact Dense.PhysicalChannel.measurable_posteriorMean _

theorem measurable_referenceField {m : ℕ} (hm : 1 ≤ m) :
    Measurable (fun q : Query m => referenceField m q.1 q.2) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_fst.inv.smul ((measurable_referenceMean hm).sub measurable_snd))
    measurable_const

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

def timeMask (t : ℝ) : ℝ := Dense.cutoff (2*t)

def mixtureCorrection {m N : ℕ} (S : Cloud m N) (t : ℝ) (x : Euc m) : Euc m :=
  (likelihoodRatio S t x/(1+likelihoodRatio S t x)) • scoreDifference S t x

def oracle {m N : ℕ} (S : Cloud m N) (esc : ℝ) : Field m := fun t x =>
  if 0 < t then referenceField m t x +
    (timeMask t * Dense.cutoff (4*energy S t x/esc^2)) • mixtureCorrection S t x
  else 0

def revealingSet {m N : ℕ} (S : Cloud m N) (esc : ℝ) : Set (Query m) :=
  {q | 1/2 < q.1 ∧ esc^2/4 < energy S q.1 q.2}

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
  exact div_pos (empiricalDensity_pos hN S ht x) (DiffusionLower.Cloud.Revised.referenceDensity_pos hm ht x)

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
      exactScore (DiffusionLower.Cloud.Revised.reference m) t x := by
  have := isProbabilityMeasure_empiricalPrior hN S
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  rw [Dense.PhysicalChannel.exactScore_eq _ (memLp_id_empiricalPrior hN S) ht,
    Dense.PhysicalChannel.exactScore_eq _ (DiffusionLower.Cloud.Revised.memLp_reference hm) ht,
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
  (measurable_empiricalDensity m N).div ((measurable_referenceDensity hm).comp measurable_snd)

theorem measurable_scoreDifference {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Measurable (fun p : Cloud m N × Query m => scoreDifference p.1 p.2.1 p.2.2) :=
  (measurable_fst.comp measurable_snd).inv.smul
    ((measurable_empiricalMean m N).sub ((measurable_referenceMean hm).comp measurable_snd))

theorem measurable_energy {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Measurable (fun p : Cloud m N × Query m => energy p.1 p.2.1 p.2.2) :=
  ((measurable_fst.comp measurable_snd).mul (measurable_likelihoodRatio hm N)).mul
    ((measurable_scoreDifference hm N).norm.pow_const 2)

theorem measurable_mixtureCorrection {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Measurable (fun p : Cloud m N × Query m => mixtureCorrection p.1 p.2.1 p.2.2) := by
  have h := measurable_likelihoodRatio hm N
  exact (h.div (measurable_const.add h)).smul (measurable_scoreDifference hm N)

theorem measurable_oracle {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (esc : ℝ) :
    Measurable (fun p : Cloud m N × Query m => oracle p.1 esc p.2.1 p.2.2) := by
  have ht : Measurable (fun p : Cloud m N × Query m => p.2.1) :=
    measurable_fst.comp measurable_snd
  have htime : Measurable (fun p : Cloud m N × Query m => timeMask p.2.1) :=
    Dense.contDiff_cutoff.continuous.measurable.comp (measurable_const.mul ht)
  have hcut : Measurable (fun p : Cloud m N × Query m =>
      Dense.cutoff (4*energy p.1 p.2.1 p.2.2/esc^2)) :=
    Dense.contDiff_cutoff.continuous.measurable.comp
      ((measurable_const.mul (measurable_energy hm N)).div_const _)
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (((measurable_referenceField hm).comp measurable_snd).add
      ((htime.mul hcut).smul (measurable_mixtureCorrection hm N))) measurable_const

theorem measurableSet_joint_revealingSet {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (esc : ℝ) :
    MeasurableSet {p : Cloud m N × Query m | p.2 ∈ revealingSet p.1 esc} :=
  (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt measurable_const (measurable_energy hm N))


theorem timeMask_eq_zero {t : ℝ} (h : t ≤ 1/2) : timeMask t = 0 := by
  apply Dense.cutoff_of_le_one
  linarith

theorem timeMask_eq_one {t : ℝ} (h : 1 ≤ t) : timeMask t = 1 := by
  apply Dense.cutoff_of_two_le
  linarith

/-- Below and outside its literal energy gate, this score agrees exactly with
the fixed reference field, at every legal query variance. -/
theorem oracle_eq_reference_of_not_mem {m N : ℕ} (S : Cloud m N)
    {esc : ℝ} (he : 0 < esc) {q : Query m} (hq : q ∉ revealingSet S esc) :
    oracle S esc q.1 q.2 = referenceField m q.1 q.2 := by
  by_cases ht : 0 < q.1
  · rw [oracle, ite_eq_left ht]
    by_cases ht' : q.1 ≤ 1/2
    · rw [timeMask_eq_zero ht', zero_mul, zero_smul, add_zero]
    · have hEn : energy S q.1 q.2 ≤ esc^2/4 := by
        apply le_of_not_gt
        intro hz
        exact hq ⟨lt_of_not_ge ht', hz⟩
      have hc : Dense.cutoff (4*energy S q.1 q.2/esc^2) = 0 :=
        Dense.cutoff_of_le_one ((div_le_iff₀ (sq_pos_of_pos he)).2 (by linarith))
      rw [hc,mul_zero,zero_smul,add_zero]
  · simp [oracle,referenceField,ht]

end DiffusionLower.SquareRoot.Revised
