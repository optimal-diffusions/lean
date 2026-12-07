import SqrtDiffusion.Algorithm.Execution.FineEulerRecord
import SqrtDiffusion.Algorithm.Execution.FineEulerNominal

/-! # Earlier-only restriction of the complete K-round fine record law -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (μ : Measure H) (s h D : ℝ) (K : ℕ)
variable (z : H → EuclideanSpace ℝ ι) (A : Set H)

def fineEulerRecordKeep : Set (FineEulerRecord H J ι) :=
  Prod.fst ⁻¹' fineEulerRetained prior s D z A

theorem measurableSet_fineEulerRecordKeep (hz : Measurable z) (hA : MeasurableSet A) :
    MeasurableSet (fineEulerRecordKeep (J := J) prior s D z A) :=
  measurable_fst (measurableSet_fineEulerRetained prior s D z A hz hA)

abbrev fineEulerKeptLaw : Measure (FineEulerRecord H J ι) :=
  (μ.map (fineEulerRecord prior hJ s h K z)).restrict (fineEulerRecordKeep prior s D z A)

omit [MeasurableSpace H] in
theorem fineEulerRecord_keep_preimage :
    fineEulerRecord prior hJ s h K z ⁻¹' fineEulerRecordKeep prior s D z A =
      fineEulerRetained prior s D z A := rfl

theorem fineEuler_record_recover (hz : Measurable z) (hA : MeasurableSet A) :
    (fineEulerKeptLaw prior hJ μ s h D K z A).map Prod.fst =
      μ.restrict (fineEulerRetained prior s D z A) := by
  rw [fineEulerKeptLaw, Measure.restrict_map (measurable_fineEulerRecord prior hJ s h K z hz)
    (measurableSet_fineEulerRecordKeep prior s D z A hz hA)]
  rw [Measure.map_map measurable_fst (measurable_fineEulerRecord prior hJ s h K z hz)]
  exact Measure.map_id

theorem fineEuler_kept_mass (hz : Measurable z) (hA : MeasurableSet A) :
    fineEulerKeptLaw prior hJ μ s h D K z A Set.univ = μ (fineEulerRetained prior s D z A) := by
  rw [fineEulerKeptLaw, Measure.restrict_apply_univ,
    Measure.map_apply (measurable_fineEulerRecord prior hJ s h K z hz)
      (measurableSet_fineEulerRecordKeep prior s D z A hz hA)]
  rfl

theorem fineEuler_record_image_eq (hz : Measurable z) (hA : MeasurableSet A)
    (j : Fin (J - 1)) :
    (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A).map
      (fun r => (fineFirstRawEvent j r).1.point) =
      (μ.restrict (fineEulerRetained prior s D z A)).map
        (fun w => Posterior.eulerMap prior s (fineNode hJ s h j - s) (z w)) := by
  rw [fineEulerKeptLaw, Measure.restrict_map (measurable_fineEulerRecord prior hJ s h (K + 1) z hz)
    (measurableSet_fineEulerRecordKeep prior s D z A hz hA)]
  rw [Measure.map_map (measurable_fineFirstPoint j) (measurable_fineEulerRecord prior hJ s h (K + 1) z hz)]
  congr 1
  funext w
  exact fineFirstRawEvent_point prior hJ s h K z w j

theorem fineEuler_record_image_le (hprior : MemLp id 2 prior)
    (hz : Measurable z) (hA : MeasurableSet A) (hh : 0 < h)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (J - 1)) :
    (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A).map
      (fun r => (fineFirstRawEvent j r).1.point) ≤
      ENNReal.ofReal (Real.exp (fineEulerNominalBudget (fineNode hJ s h j - s) D)) •
        Channel.outputLaw prior (fineNode hJ s h j) := by
  rw [fineEuler_record_image_eq prior hJ μ s h D K z A hz hA j]
  have hb := fineEuler_image_le prior hprior μ s (fineNode hJ s h j - s) D z A hz
    (sub_nonneg.mpr (fineNode_time hJ s h hh j).1.le) hdom
  simpa only [add_sub_cancel] using hb

theorem fineEuler_record_lintegral_le (hprior : MemLp id 2 prior)
    (hz : Measurable z) (hA : MeasurableSet A) (hh : 0 < h)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (J - 1))
    (f : EuclideanSpace ℝ ι → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r, f (fineFirstRawEvent j r).1.point ∂fineEulerKeptLaw prior hJ μ s h D (K + 1) z A) ≤
      ENNReal.ofReal (Real.exp (fineEulerNominalBudget (fineNode hJ s h j - s) D)) *
        ∫⁻ x, f x ∂Channel.outputLaw prior (fineNode hJ s h j) :=
  dominatedHistory_lintegral_le _ _ _ (measurable_fineFirstPoint j) _
    (fineEuler_record_image_le prior hJ μ s h D K z A hprior hz hA hh hdom j) f hf

end SqrtDiffusion.Algorithm.Execution
