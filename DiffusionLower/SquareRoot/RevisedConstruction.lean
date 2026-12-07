import DiffusionLower.Cloud.RevisedWords
import DiffusionLower.SquareRoot.Construction

/-!
# Actual fixed-size word clouds and the revised half-public prior

This retains the literal independent words on the new radius sqrt(d) ball
and the half-public, half-empirical prior (3.5). It does not reuse the old
wholly empirical target.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.SquareRoot.Revised

abbrev Word (m : ℕ) := Cloud.Revised.Word m
abbrev Cloud (m N : ℕ) := Fin N → Word m

abbrev cloudLaw (m N : ℕ) := DiffusionLower.Cloud.Revised.wordsLaw m (Fin N)

theorem isProbabilityMeasure_cloudLaw {m N : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (cloudLaw m N) :=
  DiffusionLower.Cloud.Revised.isProbabilityMeasure_wordsLaw (show 0 < m by omega) _

def empiricalPrior {m N : ℕ} (S : Cloud m N) : Measure (Euc m) :=
  ∑ j : Fin N, ENNReal.ofReal ((N : ℝ)⁻¹) • Measure.dirac (S j : Euc m)

theorem isProbabilityMeasure_empiricalPrior {m N : ℕ} (hN : 0 < N)
    (S : Cloud m N) : IsProbabilityMeasure (empiricalPrior S) := by
  constructor
  simp only [empiricalPrior, Measure.finsetSum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg N)),
    SquareRoot.sum_empiricalWeight hN, ENNReal.ofReal_one]

theorem empiricalPrior_publicBall_compl {m N : ℕ} (S : Cloud m N) :
    empiricalPrior S (DiffusionLower.Cloud.Revised.publicBall m)ᶜ = 0 := by
  classical
  simp only [empiricalPrior, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  rw [Measure.dirac_apply' _ (DiffusionLower.Cloud.Revised.measurableSet_publicBall m).compl]
  simp [(S j).property]

theorem ae_norm_empiricalPrior_le {m N : ℕ} (S : Cloud m N) :
    ∀ᵐ y ∂empiricalPrior S, ‖y‖ ≤ Real.sqrt m := by
  have h : ∀ᵐ y ∂empiricalPrior S, y ∈ DiffusionLower.Cloud.Revised.publicBall m :=
    ae_iff.mpr (empiricalPrior_publicBall_compl S)
  simpa only [DiffusionLower.Cloud.Revised.publicBall, Metric.mem_closedBall, dist_zero_right] using h

theorem memLp_id_empiricalPrior {m N : ℕ} (hN : 0 < N) (S : Cloud m N) :
    MemLp id 2 (empiricalPrior S) := by
  have := isProbabilityMeasure_empiricalPrior hN S
  exact MemLp.of_bound (by fun_prop) _ (ae_norm_empiricalPrior_le S)

theorem integrable_empiricalPrior {m N : ℕ} (S : Cloud m N)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc m → F) : Integrable f (empiricalPrior S) := by
  apply integrable_finsetSum_measure.mpr
  intro j _
  exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem integral_empiricalPrior {m N : ℕ} (S : Cloud m N)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Euc m → F) :
    ∫ y, f y ∂empiricalPrior S = ∑ j : Fin N, (N : ℝ)⁻¹ • f (S j) := by
  classical
  rw [empiricalPrior, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N))]
  · intro j _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

/-- One genuine public component of weight one-half is part of the target. -/
def mixturePrior {m N : ℕ} (S : Cloud m N) : Measure (Euc m) :=
  (2 : ℝ≥0∞)⁻¹ • (DiffusionLower.Cloud.Revised.reference m + empiricalPrior S)

theorem isProbabilityMeasure_mixturePrior {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) : IsProbabilityMeasure (mixturePrior S) := by
  let _ := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let _ := isProbabilityMeasure_empiricalPrior hN S
  constructor
  rw [mixturePrior, Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ, measure_univ]
  change (2 : ℝ≥0∞)⁻¹ * (1+1) = 1
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)

theorem ae_norm_mixturePrior_le {m N : ℕ} (S : Cloud m N) :
    ∀ᵐ y ∂mixturePrior S, ‖y‖ ≤ Real.sqrt m := by
  have href := DiffusionLower.Cloud.Revised.ae_norm_reference_le m
  have he := ae_norm_empiricalPrior_le S
  unfold mixturePrior
  exact Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨href,he⟩) _

theorem memLp_mixturePrior {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N) :
    MemLp id 2 (mixturePrior S) := by
  let _ := isProbabilityMeasure_mixturePrior hm hN S
  exact MemLp.of_bound (by fun_prop) _ (ae_norm_mixturePrior_le S)

theorem integral_mixturePrior {m N : ℕ} (S : Cloud m N)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Euc m → F)
    (hg : Integrable f (DiffusionLower.Cloud.Revised.reference m))
    (hp : Integrable f (empiricalPrior S)) :
    (∫ y, f y ∂mixturePrior S) =
      (1/2:ℝ) • ((∫ y, f y ∂DiffusionLower.Cloud.Revised.reference m) +
        ∫ y, f y ∂empiricalPrior S) := by
  rw [mixturePrior, integral_smul_measure, integral_add_measure hg hp]
  norm_num

end DiffusionLower.SquareRoot.Revised
