import DiffusionLower.Cloud.RevisedWords
import DiffusionLower.Dense.Construction

/-!
# Literal revised dense codebooks (4.1)

The ambient dimension, d, is not the number of geometric clouds, M.
The earlier proof's geometric count and mass identities are reused on M;
all words and output events are in the original ambient space.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

/-- The literal count of codebooks. -/
def cloudCount (κ : ℝ) (d : ℕ) : ℕ := ⌊κ*(d : ℝ)/(4*Real.log 2)⌋₊

abbrev WordIndex (M : ℕ) := DiffusionLower.Dense.WordIndex M

abbrev Book (d M : ℕ) := WordIndex M → Cloud.Revised.Word d

def bookLaw (d M : ℕ) : Measure (Book d M) :=
  Cloud.Revised.wordsLaw d (WordIndex M)

theorem isProbabilityMeasure_bookLaw {d : ℕ} (hd : 0 < d) (M : ℕ) :
    IsProbabilityMeasure (bookLaw d M) :=
  Cloud.Revised.isProbabilityMeasure_wordsLaw hd (WordIndex M)

abbrev atomWeight := DiffusionLower.Dense.atomWeight

theorem sum_atomWeight {M : ℕ} (hM : 1 ≤ M) (β : ℝ) :
    ∑ ij : WordIndex M, atomWeight M β ij = β :=
  DiffusionLower.Dense.sum_atomWeight hM β

/-- The actual raw background and private words of the dense construction. -/
def prior {d M : ℕ} (C : Book d M) (β : ℝ) : Measure (Euc d) :=
  ENNReal.ofReal (1 - β) • Cloud.Revised.reference d +
    ∑ ij : WordIndex M, ENNReal.ofReal (atomWeight M β ij) •
      Measure.dirac (C ij : Euc d)

theorem isProbabilityMeasure_prior {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    (C : Book d M) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    IsProbabilityMeasure (prior C β) := by
  classical
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  constructor
  simp only [prior, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ =>
    DiffusionLower.Dense.atomWeight_nonneg hβ ij), sum_atomWeight hM]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hβ') hβ]
  norm_num

theorem prior_publicBall_compl {d M : ℕ} (C : Book d M) (β : ℝ) :
    prior C β (Cloud.Revised.publicBall d)ᶜ = 0 := by
  classical
  simp only [prior, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    Cloud.Revised.reference_publicBall_compl, smul_eq_mul, mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro ij _
  rw [Measure.dirac_apply' _ (Cloud.Revised.measurableSet_publicBall d).compl]
  simp [(C ij).property]

theorem ae_norm_prior_le {d M : ℕ} (C : Book d M) (β : ℝ) :
    ∀ᵐ y ∂prior C β, ‖y‖ ≤ Real.sqrt d := by
  have h : ∀ᵐ y ∂prior C β, y ∈ Cloud.Revised.publicBall d :=
    ae_iff.mpr (prior_publicBall_compl C β)
  simpa only [Cloud.Revised.publicBall, Metric.mem_closedBall, dist_zero_right] using h

def recognition {d M : ℕ} (δ : ℝ) (C : Book d M) : Set (Euc d) :=
  Cloud.Revised.recognition δ (fun ij => (C ij : Euc d))

theorem integrable_prior {d M : ℕ} (C : Book d M) (beta : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc d → F) (hf : Integrable f (Cloud.Revised.reference d)) :
    Integrable f (prior C beta) := by
  classical
  apply Integrable.add_measure (hf.smul_measure (by simp))
  apply integrable_finsetSum_measure.mpr
  intro ij _
  exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem integral_prior {d M : ℕ} (C : Book d M) {beta : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Euc d → F) (hf : Integrable f (Cloud.Revised.reference d)) :
    ∫ y, f y ∂prior C beta = (1 - beta) • ∫ y, f y ∂Cloud.Revised.reference d +
      ∑ ij : WordIndex M, atomWeight M beta ij • f (C ij) := by
  classical
  have hi : ∀ ij : WordIndex M,
      Integrable f (ENNReal.ofReal (atomWeight M beta ij) • Measure.dirac (C ij : Euc d)) :=
    fun _ => (integrable_dirac (by simp)).smul_measure (by simp)
  rw [prior, integral_add_measure (hf.smul_measure (by simp))
    (integrable_finsetSum_measure.mpr fun ij _ => hi ij), integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hbeta'), integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (DiffusionLower.Dense.atomWeight_nonneg hbeta _)]
  · intro ij _
    exact hi ij

end
end DiffusionLower.Dense.Revised
