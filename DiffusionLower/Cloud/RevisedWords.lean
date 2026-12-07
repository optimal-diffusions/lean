import DiffusionLower.Cloud.RevisedReference
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Support

/-!
# Literal revised words and independent book draws

The ambient dimension d is separate from the number and indexing of words.
Both oracle constructions use the same conditional reference.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

namespace DiffusionLower.Cloud.Revised
noncomputable section

abbrev Word (d : ℕ) := {x : Euc d // x ∈ publicBall d}

def wordLaw (d : ℕ) : Measure (Word d) :=
  (reference d).comap Subtype.val

theorem reference_publicBall {d : ℕ} (hd : 0 < d) : reference d (publicBall d) = 1 :=
  cond_apply_self (gaussian_publicBall_ne_zero hd) (measure_ne_top _ _)

theorem reference_restrict_publicBall (d : ℕ) :
    (reference d).restrict (publicBall d) = reference d := by
  simp only [reference, ProbabilityTheory.cond, Measure.restrict_smul,
    Measure.restrict_restrict (measurableSet_publicBall d), Set.inter_self]

theorem map_wordLaw (d : ℕ) :
    (wordLaw d).map (Subtype.val : Word d → Euc d) = reference d := by
  rw [wordLaw, map_comap_subtype_coe (measurableSet_publicBall d),
    reference_restrict_publicBall]

theorem isProbabilityMeasure_wordLaw {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (wordLaw d) := by
  constructor
  rw [wordLaw, comap_subtype_coe_apply (measurableSet_publicBall d)]
  simpa only [Set.image_univ, Subtype.range_coe] using reference_publicBall hd

theorem norm_word {d : ℕ} (w : Word d) : ‖(w : Euc d)‖ ≤ Real.sqrt d := by
  simpa only [publicBall, Metric.mem_closedBall, dist_zero_right] using w.property

theorem ae_norm_reference_le (d : ℕ) : ∀ᵐ y ∂reference d, ‖y‖ ≤ Real.sqrt d := by
  have h : ∀ᵐ y ∂reference d, y ∈ publicBall d :=
    ae_iff.mpr (reference_publicBall_compl d)
  simpa only [publicBall, Metric.mem_closedBall, dist_zero_right] using h

/-- The independent word law for every finite index set. -/
def wordsLaw (d : ℕ) (ι : Type*) [Fintype ι] : Measure (ι → Word d) :=
  Measure.pi (fun _ => wordLaw d)

theorem isProbabilityMeasure_wordsLaw {d : ℕ} (hd : 0 < d) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (wordsLaw d ι) := by
  let _ := isProbabilityMeasure_wordLaw hd
  unfold wordsLaw
  infer_instance

theorem map_wordsLaw_eval {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι] (j : ι) :
    (wordsLaw d ι).map (fun Y => (Y j : Euc d)) = reference d := by
  let _ := isProbabilityMeasure_wordLaw hd
  have hj : Measurable (fun Y : ι → Word d => Y j) := measurable_pi_apply j
  change (Measure.pi (fun _ : ι => wordLaw d)).map (Subtype.val ∘ (fun Y => Y j)) = _
  rw [← Measure.map_map measurable_subtype_coe hj,
    (measurePreserving_eval (fun _ : ι => wordLaw d) j).map_eq, map_wordLaw]

end
end DiffusionLower.Cloud.Revised
