import SqrtDiffusion.Algorithm.Execution.CoarseFirstRowSemantics
import SqrtDiffusion.Algorithm.Execution.FiniteListRowMajor
import SqrtDiffusion.Algorithm.Execution.CoarseLoopMeasurable

/-! # Complete short-circuit coarse records and their observed first score row -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}

abbrev CoarseEulerRecord (H : Type*) (J : ℕ) (ι : Type*) :=
  H × CoarsePreparedResult J ι × List (ScoreEvent ι)

variable (hJ : 2 ≤ J) (s h Cstar eps L ell : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

def coarseScoreRecord (w : H) : CoarseEulerRecord H J ι :=
  (w, run score (coarsePrecorrectorProgram hJ s h Cstar (z w) eps L ell (g0 w) (g1 w) (gs w)))

theorem measurable_coarseScoreRecord (hs : Measurable (Function.uncurry score))
    (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs) :
    Measurable (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs) :=
  measurable_id.prodMk (measurable_coarsePrecorrector_run hJ s h Cstar eps L score hs ell hz h0 h1 hg)

omit [MeasurableSpace H] in
theorem coarseScoreRecord_prefix (w : H) :
    (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.1 =
      (run score (coarsePrefixProgram s h (z w) eps L ell J (g0 w) (g1 w))).1 :=
  run_coarsePrecorrector_prefix hJ s h Cstar (z w) eps L score ell (g0 w) (g1 w) (gs w)

/-- Only the actual ready prefix exposes a first nodal row. -/
def coarseFirstRow (r : CoarseEulerRecord H J ι) : List (ScoreEvent ι) :=
  if r.2.1.1.isReady then (r.2.2.drop (2+2*J)).take (J^2) else []

omit [Fintype ι] in
theorem measurable_coarseFirstRow : Measurable (coarseFirstRow (H := H) (J := J) (ι := ι)) := by
  have hp : Measurable (fun r : CoarseEulerRecord H J ι => r.2.1.1.isReady) :=
    measurable_prefixIsReady.comp measurable_snd.fst.fst
  exact ((measurable_finiteList_take (J^2)).comp
    ((measurable_finiteList_drop (2+2*J)).comp measurable_snd.snd)).ite
      ((measurableSet_singleton true).preimage hp) measurable_const

omit [MeasurableSpace H] [Fintype ι] in
theorem coarseFirstRow_notReady (r : CoarseEulerRecord H J ι) (hr : r.2.1.1.isReady = false) :
    coarseFirstRow r = [] := by simp only [coarseFirstRow, hr, Bool.false_eq_true, ite_false]

omit [MeasurableSpace H] [Fintype ι] in
theorem coarseFirstRow_length_le (r : CoarseEulerRecord H J ι) : (coarseFirstRow r).length ≤ J^2 := by
  unfold coarseFirstRow
  split
  · exact List.length_take_le _ _
  · simp

omit [MeasurableSpace H] in
theorem coarseFirstRow_ready (w : H)
    (hr : (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.1.isReady = true) :
    coarseFirstRow (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      coarseRoundEvents hJ s h (z w) (Oracle.normalizedField score s (z w)) score none := by
  rw [coarseFirstRow, ite_eq_left hr]
  apply coarsePrecorrector_firstRow_slice
  rwa [coarseScoreRecord_prefix] at hr

omit [MeasurableSpace H] in
theorem coarseFirstRow_length_ready (w : H)
    (hr : (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.1.isReady = true) :
    (coarseFirstRow (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)).length = J^2 := by
  rw [coarseFirstRow_ready hJ s h Cstar eps L ell score z g0 g1 gs w hr, coarseRoundEvents_length]

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

abbrev coarseEulerRecord := coarseScoreRecord hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs

theorem measurable_coarseEulerRecord (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) :
    Measurable (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior) :=
  measurable_coarseScoreRecord hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs
    (measurable_exactVarianceScore prior) hz h0 h1 hg

end SqrtDiffusion.Algorithm.Execution
