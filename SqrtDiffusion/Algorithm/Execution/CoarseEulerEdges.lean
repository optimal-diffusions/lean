import SqrtDiffusion.Algorithm.Execution.ExactCoarseEulerCount

/-! # Prefix refusal, empty histories and correlated retained restrictions -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar eps L ell D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (A : Set H) (μ : Measure H)

omit [MeasurableSpace H] in
theorem coarseEulerRetained_inter (B : Set H) :
    coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs (A∩B) =
      coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A ∩ B := by
  ext w
  simp only [mem_coarseEulerRetained, Set.mem_inter_iff]
  tauto

omit [MeasurableSpace H] in
theorem coarseEulerRetained_empty :
    coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs (∅ : Set H) = ∅ := by
  ext w
  simp [mem_coarseEulerRetained]

omit [MeasurableSpace H] in
theorem coarseEulerRetained_negative (hD : D < 0) :
    coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact (nominalMomentBad_of_neg prior (z w) hD) hw.2.1

theorem coarseEulerKeptLaw_zero :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A (0 : Measure H) = 0 := by
  simp only [coarseEulerKeptLaw, Measure.map_zero, Measure.restrict_zero]

theorem coarseEulerKeptLaw_empty (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs ∅ μ = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [coarseEuler_kept_mass prior hJ s h Cstar eps L ell D z g0 g1 gs ∅ μ hz h0 h1 hg MeasurableSet.empty,
    coarseEulerRetained_empty, measure_empty]

theorem coarseEulerKeptLaw_negative (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) (hD : D < 0) :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [coarseEuler_kept_mass prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA,
    coarseEulerRetained_negative prior hJ s h Cstar eps L ell D z g0 g1 gs A hD, measure_empty]

/-- Any measure restricted to actual nonready records has no observed first-row failure. -/
theorem coarseFirstRow_nonready_event_zero (Dplus : ℝ) (ν : Measure (CoarseEulerRecord H J ι)) :
    (ν.restrict {r | r.2.1.1.isReady = false}) {r | 0 < coarseFirstRowBadCount prior Dplus r} = 0 := by
  have hB : MeasurableSet {r : CoarseEulerRecord H J ι | 0 < coarseFirstRowBadCount prior Dplus r} :=
    (measurable_coarseFirstRowBadCount prior Dplus) (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | 0 < n})
  rw [Measure.restrict_apply hB]
  have he : {r : CoarseEulerRecord H J ι | 0 < coarseFirstRowBadCount prior Dplus r} ∩
      {r | r.2.1.1.isReady = false} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have hz := coarseFirstRowBadCount_notReady prior Dplus r hr.2
    have hp := hr.1
    change 0 < coarseFirstRowBadCount prior Dplus r at hp
    omega
  rw [he, measure_empty]

omit [IsProbabilityMeasure prior] in
theorem coarseEuler_further_reach_domination (hz : Measurable z)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (B : Set H) :
    (μ.restrict (A∩B)).map z ≤ Channel.outputLaw prior s :=
  (Measure.map_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) hz).trans hdom

theorem coarseEuler_restricted_moment_le (hprior : MemLp id 2 prior)
    (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs)
    (hA : MeasurableSet A) (hh : 0 < h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (i j : Fin J)
    {delta0 : ℝ} (hdelta : 0 < delta0) (htime : coarseNode hJ s h i j ≤ -Real.log delta0/2)
    (p : ℝ) (B : Set (CoarseEulerRecord H J ι)) :
    ((coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ).restrict B)
      {r | NominalScoreBad prior (16*Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support+p)
        (coarseFirstRawEvent i j r)} ≤
      min (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ B)
        (ENNReal.ofReal (Real.exp (coarseEulerBudget (coarseNode hJ s h i j-s) D L-p))) := by
  refine le_min ?_ ?_
  · simpa only [Measure.restrict_apply_univ] using measure_mono (μ :=
      (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ).restrict B)
        (Set.subset_univ {r | NominalScoreBad prior
          (16*Channel.intrinsicDimension (Fintype.card ι) delta0 prior.support+p) (coarseFirstRawEvent i j r)})
  · exact (Measure.le_iff'.mp Measure.restrict_le_self _).trans
      ((coarseEuler_record_moment_le prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
        hprior hz h0 h1 hg hA hh heps hepsL hdom i j hdelta htime p).trans (min_le_right _ _))

end SqrtDiffusion.Algorithm.Execution
