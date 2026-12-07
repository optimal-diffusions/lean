import SqrtDiffusion.Algorithm.Execution.FineEulerObservation

/-! # Genuine first-row nominal event laws at the stored query time

The whole K-round record is retained. The event uses the actual raw slot's own
time and normalized point, and its law is identified before applying CP15. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (μ : Measure H) (s h D : ℝ) (K : ℕ)
variable (z : H → EuclideanSpace ℝ ι) (A : Set H)

theorem fineEuler_kept_apply (hz : Measurable z) (hA : MeasurableSet A)
    (B : Set (FineEulerRecord H J ι)) (hB : MeasurableSet B) :
    fineEulerKeptLaw prior hJ μ s h D K z A B =
      μ (fineEulerRetained prior s D z A ∩ (fineEulerRecord prior hJ s h K z ⁻¹' B)) := by
  rw [fineEulerKeptLaw, Measure.restrict_apply hB,
    Measure.map_apply (measurable_fineEulerRecord prior hJ s h K z hz)
      (hB.inter (measurableSet_fineEulerRecordKeep prior s D z A hz hA))]
  simp only [Set.preimage_inter, fineEulerRecord_keep_preimage, Set.inter_comm]

theorem measurableSet_fineFirstBad (Dplus : ℝ) (j : Fin (J - 1)) :
    MeasurableSet {r : FineEulerRecord H J ι | NominalScoreBad prior Dplus (fineFirstRawEvent j r)} :=
  (measurable_fineFirstRawEvent j) (measurableSet_nominalScoreBad prior Dplus)

theorem fineEuler_bad_measure_eq_fixed (hz : Measurable z) (hA : MeasurableSet A)
    (Dplus : ℝ) (j : Fin (J - 1)) :
    fineEulerKeptLaw prior hJ μ s h D (K + 1) z A
      {r | NominalScoreBad prior Dplus (fineFirstRawEvent j r)} =
    fineEulerKeptLaw prior hJ μ s h D (K + 1) z A
      {r | NominalMomentBad prior (fineNode hJ s h j) (fineFirstRawEvent j r).1.point Dplus} := by
  rw [fineEuler_kept_apply prior hJ μ s h D (K + 1) z A hz hA _
    (measurableSet_fineFirstBad prior Dplus j)]
  have hB : MeasurableSet {r : FineEulerRecord H J ι |
      NominalMomentBad prior (fineNode hJ s h j) (fineFirstRawEvent j r).1.point Dplus} :=
    (measurable_fineFirstPoint j) (measurableSet_nominalMomentBad_fixed prior (fineNode hJ s h j) Dplus)
  rw [fineEuler_kept_apply prior hJ μ s h D (K + 1) z A hz hA _ hB]
  apply congrArg μ
  apply congrArg (fun B : Set H => fineEulerRetained prior s D z A ∩ B)
  ext w
  change NominalScoreBad prior Dplus (fineFirstRawEvent j (fineEulerRecord prior hJ s h (K + 1) z w)) ↔ _
  simp only [NominalScoreBad, fineFirstRawEvent_time, Set.mem_preimage, Set.mem_ofPred_eq]

theorem fineEuler_bad_measure_eq_history (hz : Measurable z) (hA : MeasurableSet A)
    (Dplus : ℝ) (j : Fin (J - 1)) :
    fineEulerKeptLaw prior hJ μ s h D (K + 1) z A
      {r | NominalScoreBad prior Dplus (fineFirstRawEvent j r)} =
      μ (fineEulerRetained prior s D z A ∩
        {w | NominalMomentBad prior (fineNode hJ s h j)
          (Posterior.eulerMap prior s (fineNode hJ s h j - s) (z w)) Dplus}) := by
  rw [fineEuler_kept_apply prior hJ μ s h D (K + 1) z A hz hA _
    (measurableSet_fineFirstBad prior Dplus j)]
  apply congrArg μ
  apply congrArg (fun B : Set H => fineEulerRetained prior s D z A ∩ B)
  ext w
  exact nominalScoreBad_firstRow_iff prior hJ s h Dplus K z w j

theorem fineEuler_record_moment_le (hprior : MemLp id 2 prior)
    (hz : Measurable z) (hA : MeasurableSet A) (hh : 0 < h)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (J - 1))
    {delta0 : ℝ} (hdelta : 0 < delta0) (htime : fineNode hJ s h j ≤ -Real.log delta0 / 2) (p : ℝ) :
    fineEulerKeptLaw prior hJ μ s h D (K + 1) z A
      {r | NominalScoreBad prior (16 * Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support + p)
        (fineFirstRawEvent j r)} ≤
      min (μ (fineEulerRetained prior s D z A))
        (ENNReal.ofReal (Real.exp (fineEulerNominalBudget (fineNode hJ s h j - s) D - p))) := by
  rw [fineEuler_bad_measure_eq_fixed prior hJ μ s h D K z A hz hA]
  have hb := nominalMoment_history_log_measure_le prior
    (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A) (fun r => (fineFirstRawEvent j r).1.point)
    (measurable_fineFirstPoint j) hdelta htime
    (fineEuler_record_image_le prior hJ μ s h D K z A hprior hz hA hh hdom j) p
  rw [fineEuler_kept_mass prior hJ μ s h D (K + 1) z A hz hA] at hb
  exact hb

theorem fineEuler_record_source_moment_le (hprior : MemLp id 2 prior)
    (hz : Measurable z) (hA : MeasurableSet A) (hh : 0 < h)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (J - 1))
    {delta0 dstar p : ℝ} (hdelta : 0 < delta0) (htime : fineNode hJ s h j ≤ -Real.log delta0 / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support ≤ dstar) (hp : 0 ≤ p) :
    fineEulerKeptLaw prior hJ μ s h D (K + 1) z A
      {r | NominalScoreBad prior (16 * (dstar + p)) (fineFirstRawEvent j r)} ≤
      min (μ (fineEulerRetained prior s D z A))
        (ENNReal.ofReal (Real.exp (fineEulerNominalBudget (fineNode hJ s h j - s) D - p))) := by
  rw [fineEuler_bad_measure_eq_fixed prior hJ μ s h D K z A hz hA]
  have hb := nominalMoment_history_source_measure_le prior
    (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A) (fun r => (fineFirstRawEvent j r).1.point)
    (measurable_fineFirstPoint j) hdelta htime hd hp (Real.exp_pos _).le
    (fineEuler_record_image_le prior hJ μ s h D K z A hprior hz hA hh hdom j)
  rw [fineEuler_kept_mass prior hJ μ s h D (K + 1) z A hz hA] at hb
  simpa only [← Real.exp_add, sub_eq_add_neg] using hb

theorem fineEuler_bad_lintegral (Dplus : ℝ) (j : Fin (J - 1)) :
    (∫⁻ r, {r | NominalScoreBad prior Dplus (fineFirstRawEvent j r)}.indicator
      (fun _ => (1 : ℝ≥0∞)) r ∂fineEulerKeptLaw prior hJ μ s h D K z A) =
      fineEulerKeptLaw prior hJ μ s h D K z A {r | NominalScoreBad prior Dplus (fineFirstRawEvent j r)} :=
  lintegral_indicator_one (measurableSet_fineFirstBad prior Dplus j)

theorem fineEuler_bad_integral (Dplus : ℝ) (j : Fin (J - 1)) :
    (∫ r, {r | NominalScoreBad prior Dplus (fineFirstRawEvent j r)}.indicator
      (fun _ => (1 : ℝ)) r ∂fineEulerKeptLaw prior hJ μ s h D K z A) =
      (fineEulerKeptLaw prior hJ μ s h D K z A).real
        {r | NominalScoreBad prior Dplus (fineFirstRawEvent j r)} :=
  integral_indicator_one (measurableSet_fineFirstBad prior Dplus j)

end SqrtDiffusion.Algorithm.Execution
