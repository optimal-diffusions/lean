import SqrtDiffusion.Algorithm.Execution.CoarseEulerMomentReal

/-! # Counts on the actual first coarse score row, preserving original slots -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
open scoped ENNReal Classical
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

omit [MeasurableSpace H] in
theorem nominalScoreCount_append (D : ℝ) (xs ys : List (ScoreEvent ι)) :
    nominalScoreCount prior D (xs++ys) = nominalScoreCount prior D xs + nominalScoreCount prior D ys := by
  simp only [nominalScoreCount, List.map_append, List.sum_append]

omit [MeasurableSpace H] in
theorem nominalScoreCount_flatten (D : ℝ) (xs : List (List (ScoreEvent ι))) :
    nominalScoreCount prior D xs.flatten = (xs.map (nominalScoreCount prior D)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatten_cons, nominalScoreCount_append, List.map_cons, List.sum_cons, ih]

def coarseFirstRowBadCount (D : ℝ) (r : CoarseEulerRecord H J ι) : ℕ :=
  nominalScoreCount prior D (coarseFirstRow r)

theorem measurable_coarseFirstRowBadCount (D : ℝ) :
    Measurable (coarseFirstRowBadCount (H := H) (J := J) prior D) :=
  (measurable_nominalScoreCount prior D).comp measurable_coarseFirstRow

theorem measurable_coarseFirstRowBadIntegrand (D : ℝ) :
    Measurable (fun r : CoarseEulerRecord H J ι => (coarseFirstRowBadCount prior D r : ℝ≥0∞)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_coarseFirstRowBadCount prior D)

omit [MeasurableSpace H] in
theorem coarseFirstRowBadCount_le (D : ℝ) (r : CoarseEulerRecord H J ι) :
    coarseFirstRowBadCount prior D r ≤ J^2 :=
  (nominalScoreCount_le_length prior D _).trans (coarseFirstRow_length_le r)

omit [MeasurableSpace H] in
theorem coarseFirstRowBadCount_notReady (D : ℝ) (r : CoarseEulerRecord H J ι)
    (hr : r.2.1.1.isReady = false) : coarseFirstRowBadCount prior D r = 0 := by
  rw [coarseFirstRowBadCount, coarseFirstRow_notReady r hr, nominalScoreCount_nil]

omit [MeasurableSpace H] in
theorem coarseFirstRowBadCount_pos_iff (D : ℝ) (r : CoarseEulerRecord H J ι) :
    0 < coarseFirstRowBadCount prior D r ↔ ∃ e ∈ coarseFirstRow r, NominalScoreBad prior D e :=
  nominalScoreCount_pos_iff prior D _

variable (hJ : 2 ≤ J) (s h Cstar eps L ell D : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

omit [MeasurableSpace H] in
theorem coarseFirstRowBadCount_ready (w : H)
    (hr : (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.1.isReady = true) :
    coarseFirstRowBadCount prior D (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      ∑ i : Fin J, ∑ j : Fin J, if NominalScoreBad prior D
        (coarseFirstRawEvent i j (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)) then 1 else 0 := by
  rw [coarseFirstRowBadCount, coarseFirstRow_ready hJ s h Cstar eps L ell score z g0 g1 gs w hr]
  simp only [coarseRoundEvents, nominalScoreCount_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    nominalScoreCount_ofFn, coarseFirstRawEvent_ready hJ s h Cstar eps L ell score z g0 g1 gs w hr]

omit [MeasurableSpace H] in
theorem coarseFirstRow_good_certificate (Dplus : ℝ) (r : CoarseEulerRecord H J ι)
    (hr : coarseFirstRowBadCount prior Dplus r = 0) :
    ∀ e ∈ coarseFirstRow r, Posterior.PosteriorExpMoment prior e.1.time e.1.point (1/32) Dplus := by
  intro e he
  apply nominalScore_good_certificate prior Dplus e
  intro hb
  have hp := (coarseFirstRowBadCount_pos_iff prior Dplus r).mpr ⟨e,he,hb⟩
  omega

end SqrtDiffusion.Algorithm.Execution
