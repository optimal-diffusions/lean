import SqrtDiffusion.Algorithm.Execution.FineEulerMoment

/-! # Ordinary probabilities and genuine-good certificates for actual fine slots -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (μ : Measure H) [IsFiniteMeasure μ] (s h D : ℝ) (K : ℕ)
variable (z : H → EuclideanSpace ℝ ι) (A : Set H)

theorem fineEuler_record_moment_real_le (hprior : MemLp id 2 prior)
    (hz : Measurable z) (hA : MeasurableSet A) (hh : 0 < h)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (J - 1))
    {delta0 : ℝ} (hdelta : 0 < delta0) (htime : fineNode hJ s h j ≤ -Real.log delta0 / 2) (p : ℝ) :
    (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A).real
      {r | NominalScoreBad prior (16 * Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support + p)
        (fineFirstRawEvent j r)} ≤
      min (μ.real (fineEulerRetained prior s D z A))
        (Real.exp (fineEulerNominalBudget (fineNode hJ s h j - s) D - p)) := by
  have hb := nominalMoment_history_real_le prior
    (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A) (fun r => (fineFirstRawEvent j r).1.point)
    (measurable_fineFirstPoint j) hdelta htime (Real.exp_pos _).le
    (fineEuler_record_image_le prior hJ μ s h D K z A hprior hz hA hh hdom j) p
  unfold Measure.real at hb ⊢
  rw [fineEuler_bad_measure_eq_fixed prior hJ μ s h D K z A hz hA]
  rw [fineEuler_kept_mass prior hJ μ s h D (K + 1) z A hz hA] at hb
  simpa only [← Real.exp_add, sub_eq_add_neg] using hb

theorem fineEuler_record_source_moment_real_le (hprior : MemLp id 2 prior)
    (hz : Measurable z) (hA : MeasurableSet A) (hh : 0 < h)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (J - 1))
    {delta0 dstar p : ℝ} (hdelta : 0 < delta0) (htime : fineNode hJ s h j ≤ -Real.log delta0 / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support ≤ dstar) (hp : 0 ≤ p) :
    (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A).real
      {r | NominalScoreBad prior (16 * (dstar + p)) (fineFirstRawEvent j r)} ≤
      min (μ.real (fineEulerRetained prior s D z A))
        (Real.exp (fineEulerNominalBudget (fineNode hJ s h j - s) D - p)) := by
  have hb := nominalMoment_history_source_real_le prior
    (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A) (fun r => (fineFirstRawEvent j r).1.point)
    (measurable_fineFirstPoint j) hdelta htime hd hp (Real.exp_pos _).le
    (fineEuler_record_image_le prior hJ μ s h D K z A hprior hz hA hh hdom j)
  unfold Measure.real at hb ⊢
  rw [fineEuler_bad_measure_eq_fixed prior hJ μ s h D K z A hz hA]
  rw [fineEuler_kept_mass prior hJ μ s h D (K + 1) z A hz hA] at hb
  simpa only [← Real.exp_add, sub_eq_add_neg] using hb

omit [IsFiniteMeasure μ] in
theorem fineEuler_node_certificate (Dplus : ℝ) (j : Fin (J - 1)) :
    MeasurableSet {r : FineEulerRecord H J ι | NominalScoreBad prior Dplus (fineFirstRawEvent j r)} ∧
      ∀ r : FineEulerRecord H J ι, ¬NominalScoreBad prior Dplus (fineFirstRawEvent j r) →
        Posterior.PosteriorExpMoment prior (fineFirstRawEvent j r).1.time
          (fineFirstRawEvent j r).1.point (1 / 32) Dplus :=
  ⟨measurableSet_fineFirstBad prior Dplus j, fun r hr => nominalScore_good_certificate prior Dplus (fineFirstRawEvent j r) hr⟩

end SqrtDiffusion.Algorithm.Execution
