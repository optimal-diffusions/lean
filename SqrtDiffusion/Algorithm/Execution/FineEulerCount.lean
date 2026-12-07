import SqrtDiffusion.Algorithm.Execution.FineEulerMoment

/-! # Exact count integrals of the actually executed first fine row

Finite summation preserves every original slot. The node events need not be
independent, and the whole retained record law remains unnormalized. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal Classical
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (μ : Measure H) (s h D : ℝ) (K : ℕ)
variable (z : H → EuclideanSpace ℝ ι) (A : Set H)

theorem fineEuler_kept_eq_map (hz : Measurable z) (hA : MeasurableSet A) :
    fineEulerKeptLaw prior hJ μ s h D K z A =
      (μ.restrict (fineEulerRetained prior s D z A)).map (fineEulerRecord prior hJ s h K z) := by
  rw [fineEulerKeptLaw, Measure.restrict_map (measurable_fineEulerRecord prior hJ s h K z hz)
    (measurableSet_fineEulerRecordKeep prior s D z A hz hA)]
  rfl

theorem measurable_fineFirstRowBadIntegrand (Dplus : ℝ) :
    Measurable (fun r : FineEulerRecord H J ι => (fineFirstRowBadCount prior Dplus r : ℝ≥0∞)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_fineFirstRowBadCount prior Dplus)

theorem fineEuler_countExpectation_eq_sum (hz : Measurable z) (hA : MeasurableSet A) (Dplus : ℝ) :
    (∫⁻ r, (fineFirstRowBadCount prior Dplus r : ℝ≥0∞)
      ∂fineEulerKeptLaw prior hJ μ s h D (K + 1) z A) =
      ∑ j : Fin (J - 1), fineEulerKeptLaw prior hJ μ s h D (K + 1) z A
        {r | NominalScoreBad prior Dplus (fineFirstRawEvent j r)} := by
  have hr := measurable_fineEulerRecord prior hJ s h (K + 1) z hz
  have he (w : H) :
      (fineFirstRowBadCount prior Dplus (fineEulerRecord prior hJ s h (K + 1) z w) : ℝ≥0∞) =
      ∑ j : Fin (J - 1), if NominalScoreBad prior Dplus
        (fineFirstRawEvent j (fineEulerRecord prior hJ s h (K + 1) z w)) then (1 : ℝ≥0∞) else 0 := by
    rw [fineFirstRowBadCount_succ, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have hm (j : Fin (J - 1)) : Measurable (fun w : H =>
      if NominalScoreBad prior Dplus (fineFirstRawEvent j (fineEulerRecord prior hJ s h (K + 1) z w))
        then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite (hr (measurableSet_fineFirstBad prior Dplus j)) measurable_const
  rw [fineEuler_kept_eq_map prior hJ μ s h D (K + 1) z A hz hA,
    lintegral_map (measurable_fineFirstRowBadIntegrand prior Dplus) hr]
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun j _ => hm j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_apply hr (measurableSet_fineFirstBad prior Dplus j)]
  exact lintegral_indicator_one (hr (measurableSet_fineFirstBad prior Dplus j))

theorem fineEuler_countExpectation_zero (hz : Measurable z) (hA : MeasurableSet A) (Dplus : ℝ) :
    (∫⁻ r, (fineFirstRowBadCount prior Dplus r : ℝ≥0∞)
      ∂fineEulerKeptLaw prior hJ μ s h D 0 z A) = 0 := by
  rw [fineEuler_kept_eq_map prior hJ μ s h D 0 z A hz hA,
    lintegral_map (measurable_fineFirstRowBadIntegrand prior Dplus)
      (measurable_fineEulerRecord prior hJ s h 0 z hz)]
  simp only [fineFirstRowBadCount_zero, Nat.cast_zero, lintegral_zero]

theorem fineEuler_count_integrable [IsFiniteMeasure μ] (Dplus : ℝ) :
    Integrable (fun r : FineEulerRecord H J ι => (fineFirstRowBadCount prior Dplus r : ℝ))
      (fineEulerKeptLaw prior hJ μ s h D K z A) :=
  natCount_integrable _ _ (measurable_fineFirstRowBadCount prior Dplus) ((J - 1 : ℕ) : ℝ)
    (ae_of_all _ fun r => by exact_mod_cast fineFirstRowBadCount_le prior Dplus r)

theorem fineEuler_countExpectation_ne_top [IsFiniteMeasure μ] (Dplus : ℝ) :
    (∫⁻ r, (fineFirstRowBadCount prior Dplus r : ℝ≥0∞)
      ∂fineEulerKeptLaw prior hJ μ s h D K z A) ≠ ∞ :=
  natCount_lintegral_ne_top _ _ ((J - 1 : ℕ) : ℝ)
    (ae_of_all _ fun r => by exact_mod_cast fineFirstRowBadCount_le prior Dplus r)

end SqrtDiffusion.Algorithm.Execution
