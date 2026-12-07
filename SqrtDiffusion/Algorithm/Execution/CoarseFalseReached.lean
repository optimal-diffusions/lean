import SqrtDiffusion.Algorithm.Execution.CoarseSeedLaw
import SqrtDiffusion.Algorithm.Execution.FiniteListPredicates

/-! # False decisions of actually reached coarse tests, from returned data -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram Set
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The actual tested Frobenius norm at an auxiliary nominal point. -/
def coarseAuxFrobenius (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z x : E) : ℝ :=
  Real.sqrt (Posterior.frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z x))

def CoarseAuxFalse {J : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) (L : ℝ) (r : CoarseAuxRecord J ι) : Prop :=
  (r.2.2.2.momentStatistic ≤ L ∧ 3 * L < coarseAuxFrobenius prior s h z r.2.1) ∨
    (L < r.2.2.2.momentStatistic ∧ coarseAuxFrobenius prior s h z r.2.1 ≤ L / 4)

def CoarseAuxListFalse {J : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) (L : ℝ) (rs : List (CoarseAuxRecord J ι)) : Prop :=
  ∃ r ∈ rs, CoarseAuxFalse prior s h z L r

def CoarseRoundsFalse {J : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) (L : ℝ) (rs : List (CoarseRoundRecord J ι)) : Prop :=
  ∃ rr ∈ rs, CoarseAuxListFalse prior s h z L rr.2.2

def CoarseFalseReached {J : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (s h : ℝ) (z : E) (L ell : ℝ) (r : CoarsePreparedResult J ι) : Prop :=
  FalseReached L ell (prefixF0 prior s z) (prefixF1 prior s h z)
    (Tests.exactMixedTimeJeffreys prior s z (Real.exp (3 * h))) r.1 ∨
    CoarseRoundsFalse prior s h z L r.2.2.2.2

variable {J : ℕ} (hJ : 2 ≤ J)

/-- A default is used only for measurable list-coordinate proofs, never by the execution. -/
def coarseAuxRecordDefault : CoarseAuxRecord J ι :=
  (((⟨0, by omega⟩, ⟨0, by omega⟩), false), 0, (fun _ => 0),
    Tests.runExactMoment (fun _ _ => 0) 0 1 0 0 1 J (fun _ => 0))

theorem measurable_coarseAuxFalse (prior : Measure E) [IsProbabilityMeasure prior] (s h L : ℝ) :
    Measurable (fun q : E × CoarseAuxRecord J ι => CoarseAuxFalse prior s h q.1 L q.2) := by
  have hS : Measurable (fun q : E × CoarseAuxRecord J ι => q.2.2.2.2.momentStatistic) :=
    measurable_momentStatistic.comp measurable_snd.snd.snd.snd
  have hF : Measurable (fun q : E × CoarseAuxRecord J ι => coarseAuxFrobenius prior s h q.1 q.2.2.1) :=
    (Tests.measurable_historyTestedFrobeniusSq prior (fun _ => s) (fun _ => Real.exp (3 * h))
      Prod.fst (fun q : E × CoarseAuxRecord J ι => q.2.2.1)
      measurable_const measurable_const measurable_fst measurable_snd.snd.fst).sqrt
  apply measurable_to_prop
  simp only [Set.preimage_singleton_true]
  exact ((measurableSet_le hS measurable_const).inter (measurableSet_lt measurable_const hF)).union
    ((measurableSet_lt measurable_const hS).inter (measurableSet_le hF measurable_const))

include hJ in
theorem measurable_coarseAuxListFalse (prior : Measure E) [IsProbabilityMeasure prior] (s h L : ℝ) :
    Measurable (fun q : E × List (CoarseAuxRecord J ι) => CoarseAuxListFalse prior s h q.1 L q.2) := by
  have hP : Measurable (fun q : (E × List (CoarseAuxRecord J ι)) × CoarseAuxRecord J ι =>
      CoarseAuxFalse prior s h q.1.1 L q.2) :=
    (measurable_coarseAuxFalse (J := J) prior s h L).comp (measurable_fst.fst.prodMk measurable_snd)
  exact measurable_exists_mem_finiteList (coarseAuxRecordDefault hJ)
    (fun q : E × List (CoarseAuxRecord J ι) => fun r => CoarseAuxFalse prior s h q.1 L r)
    hP (measurable_snd : Measurable (Prod.snd : E × List (CoarseAuxRecord J ι) → _))

include hJ in
theorem measurable_coarseRoundsFalse (prior : Measure E) [IsProbabilityMeasure prior] (s h L : ℝ) :
    Measurable (fun q : E × List (CoarseRoundRecord J ι) => CoarseRoundsFalse prior s h q.1 L q.2) := by
  have hP : Measurable (fun q : (E × List (CoarseRoundRecord J ι)) × CoarseRoundRecord J ι =>
      CoarseAuxListFalse prior s h q.1.1 L q.2.2.2) :=
    (measurable_coarseAuxListFalse hJ prior s h L).comp
      (measurable_fst.fst.prodMk measurable_snd.snd.snd)
  exact measurable_exists_mem_finiteList
    (((fun _ _ => (0 : E)), false, []) : CoarseRoundRecord J ι)
    (fun q : E × List (CoarseRoundRecord J ι) => fun rr => CoarseAuxListFalse prior s h q.1 L rr.2.2)
    hP (measurable_snd : Measurable (Prod.snd : E × List (CoarseRoundRecord J ι) → _))

variable {H : Type v} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s h Cstar δ L ell : ℝ) (z : H → EuclideanSpace ℝ ι)

def coarseHistoryFalseEvent : Set (H × CoarseSeed J ι) :=
  {q | CoarseFalseReached prior s h (z q.1) L ell
    (coarseHistoryRun hJ s h Cstar δ L ell (exactVarianceScore prior) z q).1}

omit [MeasurableSpace H] in
theorem coarseHistoryFalseEvent_split (q : H × CoarseSeed J ι) :
    q ∈ coarseHistoryFalseEvent hJ prior s h Cstar δ L ell z ↔
      (q.1, q.2.1) ∈ coarsePrefixHistoryFalseEvent prior (fun _ => s) (fun _ => h) z
        (fun _ => δ) (fun _ => L) (fun _ => ell) J ∨
      CoarseRoundsFalse prior s h (z q.1) L
        (coarseHistoryRun hJ s h Cstar δ L ell (exactVarianceScore prior) z q).1.2.2.2.2 := by
  change (_ ∨ _) ↔ (_ ∨ _)
  rw [show (coarseHistoryRun hJ s h Cstar δ L ell (exactVarianceScore prior) z q).1.1 =
    (run (exactVarianceScore prior) (coarsePrefixProgram s h (z q.1) δ L ell J q.2.1.1 q.2.1.2)).1 from
      run_coarsePrecorrector_prefix hJ s h Cstar (z q.1) δ L (exactVarianceScore prior) ell _ _ _]
  rfl

theorem measurableSet_coarseHistoryFalseEvent (hz : Measurable z) :
    MeasurableSet (coarseHistoryFalseEvent hJ prior s h Cstar δ L ell z) := by
  have hp : MeasurableSet ((fun q : H × CoarseSeed J ι => (q.1, q.2.1)) ⁻¹'
      coarsePrefixHistoryFalseEvent prior (fun _ => s) (fun _ => h) z
        (fun _ => δ) (fun _ => L) (fun _ => ell) J) :=
    (measurableSet_coarsePrefixHistoryFalseEvent prior (fun _ : H => s) (fun _ : H => h) z
    (fun _ : H => δ) (fun _ : H => L) (fun _ : H => ell) J
    measurable_const measurable_const hz measurable_const measurable_const measurable_const).preimage
      (measurable_fst.prodMk measurable_snd.fst)
  have hr := measurable_coarseHistoryRun hJ s h Cstar δ L ell (exactVarianceScore prior) z
    (measurable_exactVarianceScore prior) hz
  have ha := ((measurable_coarseRoundsFalse hJ prior s h L).comp
    ((hz.comp measurable_fst).prodMk hr.fst.snd.snd.snd.snd)).setOf
  convert hp.union ha using 1
  ext q
  exact coarseHistoryFalseEvent_split hJ prior s h Cstar δ L ell z q

end SqrtDiffusion.Algorithm.Execution
