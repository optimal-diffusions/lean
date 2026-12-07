import DiffusionLower.Cloud.Reference
import DiffusionLower.Dense.Grid
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The actual dense prior and independent private words

Source: `main_lower.tex`, `constr:dense-prior` and `eq:local-prior`.
The ball-valued carrier ensures that every book satisfies the public support
promise. Its product law pushes forward to the actual independent reference
draws; this is not a restriction to statistically good books.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Dense
noncomputable section

/-- A private word belongs to the public ball. -/
abbrev Word (m : ℕ) := {y : Euc m // y ∈ Cloud.publicBall m}

/-- Zero-based cloud indices, with the source's exact cloud sizes. -/
abbrev WordIndex (m : ℕ) := Σ i : Fin m, Fin (cloudSize m i)

/-- All private words, including repetitions. -/
abbrev Book (m : ℕ) := WordIndex m → Word m

/-- The reference law represented on its full-measure public ball. -/
def wordLaw (m : ℕ) : Measure (Word m) :=
  (Cloud.reference m).comap Subtype.val

theorem reference_publicBall (hm : 1 ≤ m) :
    Cloud.reference m (Cloud.publicBall m) = 1 := by
  exact cond_apply_self (Cloud.gaussian_publicBall_ne_zero hm) (measure_ne_top _ _)

theorem reference_restrict_publicBall (m : ℕ) :
    (Cloud.reference m).restrict (Cloud.publicBall m) = Cloud.reference m := by
  simp only [Cloud.reference, ProbabilityTheory.cond, Measure.restrict_smul,
    Measure.restrict_restrict (Cloud.measurableSet_publicBall m), Set.inter_self]

theorem map_wordLaw (m : ℕ) :
    (wordLaw m).map (Subtype.val : Word m → Euc m) = Cloud.reference m := by
  rw [wordLaw, map_comap_subtype_coe (Cloud.measurableSet_publicBall m),
    reference_restrict_publicBall]

theorem isProbabilityMeasure_wordLaw (hm : 1 ≤ m) :
    IsProbabilityMeasure (wordLaw m) := by
  constructor
  rw [wordLaw, comap_subtype_coe_apply (Cloud.measurableSet_publicBall m)]
  simpa only [Set.image_univ, Subtype.range_coe] using reference_publicBall hm

/-- The literal independent finite product of all private word laws. -/
def bookLaw (m : ℕ) : Measure (Book m) := Measure.pi (fun _ => wordLaw m)

theorem isProbabilityMeasure_bookLaw (hm : 1 ≤ m) :
    IsProbabilityMeasure (bookLaw m) := by
  have := isProbabilityMeasure_wordLaw hm
  unfold bookLaw
  infer_instance

/-- The public per-cloud weight. -/
def omega (m : ℕ) (beta : ℝ) : ℝ := beta / m

/-- Each word in a cloud receives the same portion of that cloud's mass. -/
def atomWeight (m : ℕ) (beta : ℝ) (ij : WordIndex m) : ℝ :=
  omega m beta / cloudSize m ij.1

theorem sum_atomWeight (hm : 1 ≤ m) (beta : ℝ) :
    ∑ ij : WordIndex m, atomWeight m beta ij = beta := by
  classical
  rw [Fintype.sum_sigma]
  simp only [atomWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn (i : Fin m) : (cloudSize m i : ℝ) ≠ 0 := by
    exact_mod_cast (cloudSize_pos m i).ne'
  simp only [mul_div_cancel₀ _ (hn _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, omega]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp

/-- The actual background-plus-dense-atomic prior. -/
def prior {m : ℕ} (C : Book m) (beta : ℝ) : Measure (Euc m) :=
  ENNReal.ofReal (1 - beta) • Cloud.reference m +
    ∑ ij : WordIndex m, ENNReal.ofReal (atomWeight m beta ij) •
      Measure.dirac (C ij : Euc m)

theorem atomWeight_nonneg {m : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) (ij : WordIndex m) :
    0 ≤ atomWeight m beta ij := by
  unfold atomWeight omega
  positivity

theorem isProbabilityMeasure_prior {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) :
    IsProbabilityMeasure (prior C beta) := by
  classical
  have := Cloud.isProbabilityMeasure_reference hm
  constructor
  simp only [prior, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ => atomWeight_nonneg hbeta ij),
    sum_atomWeight hm]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hbeta') hbeta]
  norm_num

theorem prior_publicBall_compl {m : ℕ} (C : Book m) (beta : ℝ) :
    prior C beta (Cloud.publicBall m)ᶜ = 0 := by
  classical
  have hr : Cloud.reference m (Cloud.publicBall m)ᶜ = 0 := by
    rw [Cloud.reference_apply]
    simp
  simp only [prior, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply, hr,
    smul_eq_mul, mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro ij _
  rw [Measure.dirac_apply' _ (Cloud.measurableSet_publicBall m).compl]
  simp [(C ij).property]

theorem norm_word {m : ℕ} (y : Word m) : ‖(y : Euc m)‖ ≤ 3 * Real.sqrt m := by
  simpa only [Cloud.publicBall, Metric.mem_closedBall, dist_zero_right] using y.property

theorem ae_norm_reference_le (m : ℕ) :
    ∀ᵐ y ∂Cloud.reference m, ‖y‖ ≤ 3 * Real.sqrt m := by
  have h : ∀ᵐ y ∂Cloud.reference m, y ∈ Cloud.publicBall m := by
    apply ae_iff.mpr
    change Cloud.reference m (Cloud.publicBall m)ᶜ = 0
    rw [Cloud.reference_apply]
    simp
  simpa only [Cloud.publicBall, Metric.mem_closedBall, dist_zero_right] using h

theorem ae_norm_prior_le {m : ℕ} (C : Book m) (beta : ℝ) :
    ∀ᵐ y ∂prior C beta, ‖y‖ ≤ 3 * Real.sqrt m := by
  have h : ∀ᵐ y ∂prior C beta, y ∈ Cloud.publicBall m :=
    ae_iff.mpr (prior_publicBall_compl C beta)
  simpa only [Cloud.publicBall, Metric.mem_closedBall, dist_zero_right] using h

theorem memLp_id_reference (hm : 1 ≤ m) : MemLp id 2 (Cloud.reference m) := by
  have := Cloud.isProbabilityMeasure_reference hm
  exact MemLp.of_bound (by fun_prop) _ (ae_norm_reference_le m)

theorem memLp_id_prior {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) :
    MemLp id 2 (prior C beta) := by
  have := isProbabilityMeasure_prior hm C hbeta hbeta'
  exact MemLp.of_bound (by fun_prop) _ (ae_norm_prior_le C beta)

theorem integrable_prior {m : ℕ} (C : Book m) (beta : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc m → F) (hf : Integrable f (Cloud.reference m)) :
    Integrable f (prior C beta) := by
  classical
  apply Integrable.add_measure (hf.smul_measure (by simp))
  apply integrable_finsetSum_measure.mpr
  intro ij _
  exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem integral_prior {m : ℕ} (C : Book m) {beta : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Euc m → F) (hf : Integrable f (Cloud.reference m)) :
    ∫ y, f y ∂prior C beta = (1 - beta) • ∫ y, f y ∂Cloud.reference m +
      ∑ ij : WordIndex m, atomWeight m beta ij • f (C ij) := by
  classical
  have hi : ∀ ij : WordIndex m,
      Integrable f (ENNReal.ofReal (atomWeight m beta ij) • Measure.dirac (C ij : Euc m)) :=
    fun _ => (integrable_dirac (by simp)).smul_measure (by simp)
  rw [prior, integral_add_measure (hf.smul_measure (by simp))
    (integrable_finsetSum_measure.mpr fun ij _ => hi ij), integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hbeta'), integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (atomWeight_nonneg hbeta _)]
  · intro ij _
    exact hi ij

end
end DiffusionLower.Dense
