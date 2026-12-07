import SqrtDiffusion.Algorithm.Execution.ExactFineEulerCount

/-! # Empty execution, retained restrictions and genuine-good row consequences -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (μ : Measure H) (s h D : ℝ) (K : ℕ)
variable (z : H → EuclideanSpace ℝ ι) (A : Set H)

omit [MeasurableSpace H] in
theorem fineEulerRetained_inter (B : Set H) :
    fineEulerRetained prior s D z (A ∩ B) = fineEulerRetained prior s D z A ∩ B := by
  ext w
  simp only [fineEulerRetained, Set.mem_inter_iff, Set.mem_preimage]
  tauto

omit [MeasurableSpace H] in
theorem fineEulerRetained_empty : fineEulerRetained prior s D z (∅ : Set H) = ∅ := by
  simp only [fineEulerRetained, Set.empty_inter]

omit [MeasurableSpace H] in
theorem fineEulerRetained_negative (hD : D < 0) : fineEulerRetained prior s D z A = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact (nominalMomentBad_of_neg prior (z w) hD) hw.2

omit [IsProbabilityMeasure prior] in
theorem fineEuler_further_reach_domination (hz : Measurable z)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (B : Set H) :
    (μ.restrict (A ∩ B)).map z ≤ Channel.outputLaw prior s :=
  (Measure.map_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) hz).trans hdom

theorem fineEulerKeptLaw_zero : fineEulerKeptLaw prior hJ (0 : Measure H) s h D K z A = 0 := by
  simp only [fineEulerKeptLaw, Measure.map_zero, Measure.restrict_zero]

theorem fineEulerKeptLaw_empty (hz : Measurable z) :
    fineEulerKeptLaw prior hJ μ s h D K z ∅ = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [fineEuler_kept_mass prior hJ μ s h D K z ∅ hz MeasurableSet.empty,
    fineEulerRetained_empty, measure_empty]

theorem fineEulerKeptLaw_negative (hz : Measurable z) (hA : MeasurableSet A) (hD : D < 0) :
    fineEulerKeptLaw prior hJ μ s h D K z A = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [fineEuler_kept_mass prior hJ μ s h D K z A hz hA,
    fineEulerRetained_negative prior s D z A hD, measure_empty]

theorem fineEuler_no_firstRow_event (hz : Measurable z) (hA : MeasurableSet A) (Dplus : ℝ) :
    fineEulerKeptLaw prior hJ μ s h D 0 z A {r | 0 < fineFirstRowBadCount prior Dplus r} = 0 := by
  apply le_antisymm _ bot_le
  have hb := natCount_measure_pos_le_lintegral (fineEulerKeptLaw prior hJ μ s h D 0 z A)
    _ (measurable_fineFirstRowBadCount prior Dplus)
  rwa [fineEuler_countExpectation_zero prior hJ μ s h D z A hz hA Dplus] at hb

theorem fineEuler_restricted_moment_le (hprior : MemLp id 2 prior)
    (hz : Measurable z) (hA : MeasurableSet A) (hh : 0 < h)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (j : Fin (J - 1))
    {delta0 : ℝ} (hdelta : 0 < delta0) (htime : fineNode hJ s h j ≤ -Real.log delta0 / 2)
    (p : ℝ) (B : Set (FineEulerRecord H J ι)) :
    ((fineEulerKeptLaw prior hJ μ s h D (K + 1) z A).restrict B)
      {r | NominalScoreBad prior (16 * Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support + p)
        (fineFirstRawEvent j r)} ≤
      min (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A B)
        (ENNReal.ofReal (Real.exp (fineEulerNominalBudget (fineNode hJ s h j - s) D - p))) := by
  refine le_min ?_ ?_
  · simpa only [Measure.restrict_apply_univ] using measure_mono (μ :=
      (fineEulerKeptLaw prior hJ μ s h D (K + 1) z A).restrict B) (Set.subset_univ
      {r | NominalScoreBad prior (16 * Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support + p)
        (fineFirstRawEvent j r)})
  · exact (Measure.le_iff'.mp Measure.restrict_le_self _).trans
      ((fineEuler_record_moment_le prior hJ μ s h D K z A hprior hz hA hh hdom j hdelta htime p).trans
        (min_le_right _ _))

omit [MeasurableSpace H] in
theorem fineFirstRow_good_certificate (Dplus : ℝ) (r : FineEulerRecord H J ι)
    (hr : fineFirstRowBadCount prior Dplus r = 0) :
    ∀ e ∈ fineFirstRow r, Posterior.PosteriorExpMoment prior e.1.time e.1.point (1 / 32) Dplus := by
  intro e he
  apply nominalScore_good_certificate prior Dplus e
  intro hb
  have hp := (nominalScoreCount_pos_iff prior Dplus (fineFirstRow r)).mpr ⟨e, he, hb⟩
  change 0 < fineFirstRowBadCount prior Dplus r at hp
  omega

end SqrtDiffusion.Algorithm.Execution
