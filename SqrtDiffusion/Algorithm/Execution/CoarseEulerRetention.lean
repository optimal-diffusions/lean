import SqrtDiffusion.Algorithm.Execution.CoarseEulerRawSlots

/-! # Earlier-execution retention for the actual first coarse row

Only reaching, genuine start moment, baseline joint-goodness and prefix readiness
are retained. Every later auxiliary failure remains in the full output law. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def coarseEulerKeep (s eps D : ℝ) (z : H → EuclideanSpace ℝ ι) (A : Set H) :
    Set (CoarseEulerRecord H J ι) :=
  {r | r.1 ∈ A ∧ Posterior.PosteriorExpMoment prior s (z r.1) (1/32) D ∧
    ¬ ObservedMomentJointBad prior (z r.1)
      (momentObservation s 1 eps (z r.1) (prefixBaselineData r.2.1.1)) ∧ r.2.1.1.isReady = true}

theorem measurableSet_coarseEulerKeep (s eps D : ℝ) (z : H → EuclideanSpace ℝ ι)
    (A : Set H) (hz : Measurable z) (hA : MeasurableSet A) :
    MeasurableSet (coarseEulerKeep (J := J) prior s eps D z A) := by
  have hx : Measurable (fun r : CoarseEulerRecord H J ι => z r.1) := hz.comp measurable_fst
  have hb : Measurable (fun r : CoarseEulerRecord H J ι => prefixBaselineData r.2.1.1) :=
    measurable_prefixBaselineData.comp measurable_snd.fst.fst
  have ho : Measurable (fun r : CoarseEulerRecord H J ι =>
      momentObservation s 1 eps (z r.1) (prefixBaselineData r.2.1.1)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk (hx.prodMk hb)))
  have hbad : MeasurableSet {r : CoarseEulerRecord H J ι | ObservedMomentJointBad prior (z r.1)
      (momentObservation s 1 eps (z r.1) (prefixBaselineData r.2.1.1))} :=
    ((measurable_observedMomentJointBad prior).comp (hx.prodMk ho)).setOf
  have hm : MeasurableSet {r : CoarseEulerRecord H J ι |
      Posterior.PosteriorExpMoment prior s (z r.1) (1/32) D} :=
    hx (measurableSet_fineEulerStartGood prior s D)
  have hp : MeasurableSet {r : CoarseEulerRecord H J ι | r.2.1.1.isReady = true} :=
    (measurableSet_singleton true).preimage (measurable_prefixIsReady.comp measurable_snd.fst.fst)
  exact (measurable_fst hA).inter (hm.inter (hbad.compl.inter hp))

variable (hJ : 2 ≤ J) (s h Cstar eps L ell D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (A : Set H)

def coarseEulerRetained : Set H :=
  coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior ⁻¹' coarseEulerKeep prior s eps D z A

theorem measurableSet_coarseEulerRetained (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) :
    MeasurableSet (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A) :=
  (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg)
    (measurableSet_coarseEulerKeep prior s eps D z A hz hA)

omit [MeasurableSpace H] in
theorem mem_coarseEulerRetained (w : H) :
    w ∈ coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A ↔
      w ∈ A ∧ Posterior.PosteriorExpMoment prior s (z w) (1/32) D ∧
        ¬ ObservedMomentJointBad prior (z w) (momentObservation s 1 eps (z w)
          (prefixBaseline (exactVarianceScore prior) s (z w) eps J (g0 w))) ∧
        (run (exactVarianceScore prior) (coarsePrefixProgram s h (z w) eps L ell J (g0 w) (g1 w))).1.isReady = true := by
  simp only [coarseEulerRetained, Set.mem_preimage, coarseEulerKeep, Set.mem_ofPred_eq,
    coarseEulerRecord, coarseScoreRecord_prefix, run_coarsePrefix_baseline]
  rfl

omit [MeasurableSpace H] in
theorem coarseEulerRetained_auxiliary_independent
    (gs' : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) :
    coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A =
      coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs' A := by
  ext w
  rw [mem_coarseEulerRetained, mem_coarseEulerRetained]

omit [MeasurableSpace H] in
theorem coarseEulerRetained_ready {w : H}
    (hw : w ∈ coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A) :
    (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w).2.1.1.isReady = true := hw.2.2.2

omit [MeasurableSpace H] in
theorem coarseEulerRetained_startGood (heps : 0 < eps) (hepsL : eps ≤ L) :
    coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A ⊆ z ⁻¹' eulerStartGood prior s D L := by
  intro w hw
  obtain ⟨_, hm, hb, hp⟩ := (mem_coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A w).mp hw
  have hs : (run (exactVarianceScore prior) (coarsePrefixProgram s h (z w) eps L ell J (g0 w) (g1 w))).1.startPassed = true := by
    generalize (run (exactVarianceScore prior) (coarsePrefixProgram s h (z w) eps L ell J (g0 w) (g1 w))).1 = pr at hp ⊢
    cases pr <;> simp_all [CoarsePrefixResult.isReady, CoarsePrefixResult.startPassed]
  rw [prefix_startPassed, decide_eq_true_eq] at hs
  exact ⟨hm, baselineJointGood_covariance prior s eps L (z w) _ heps hepsL hb hs⟩

variable (μ : Measure H)
abbrev coarseEulerKeptLaw :=
  (μ.map (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior)).restrict
    (coarseEulerKeep prior s eps D z A)

theorem coarseEuler_kept_eq_map (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ =
      (μ.restrict (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A)).map
        (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior) := by
  rw [coarseEulerKeptLaw, Measure.restrict_map
    (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg)
    (measurableSet_coarseEulerKeep prior s eps D z A hz hA)]
  rfl

theorem coarseEuler_record_recover (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) :
    (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ).map Prod.fst =
      μ.restrict (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A) := by
  rw [coarseEuler_kept_eq_map prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA,
    Measure.map_map measurable_fst
      (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg)]
  exact Measure.map_id

theorem coarseEuler_kept_mass (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) :
    coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ Set.univ =
      μ (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A) := by
  rw [coarseEulerKeptLaw, Measure.restrict_apply_univ, Measure.map_apply
    (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg)
    (measurableSet_coarseEulerKeep prior s eps D z A hz hA)]
  rfl

end SqrtDiffusion.Algorithm.Execution
