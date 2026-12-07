import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryTrace
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryReach

/-! # Raw base and probe events of each actually completed auxiliary test -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram MeasureTheory
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h Cstar eps L ell : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

theorem coarseAuxSlice_actual (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)) :
    coarseAuxSlice k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      (run score (coarseAuxTestProgram hJ s h Cstar (z w) (Oracle.normalizedField score s (z w)) eps
        (coarsePotentialRoundRecord hJ s h Cstar (z w) (Oracle.normalizedField score s (z w))
          eps L score (gs w) none k).1 ((coarseAuxOrdinal J).symm l) (gs w k ((coarseAuxOrdinal J).symm l)))).2 := by
  obtain ⟨hk, hl⟩ := (coarseAuxReach_actual_row_iff hJ s h Cstar eps L ell score z g0 g1 gs k l.val w).mp hr
  rw [coarseAuxSlice, ite_eq_left (show l.val < (coarseAuxRecords k.val _).length from hr)]
  exact coarsePrecorrector_aux_slice hJ s h Cstar (z w) eps L score ell (g0 w) (g1 w) (gs w) k l hk hl

theorem coarseAuxSlice_length (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)) :
    (coarseAuxSlice k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)).length = J+1 := by
  rw [coarseAuxSlice_actual hJ s h Cstar eps L ell score z g0 g1 gs k l w hr]
  exact (coarseAuxTestProgram_exactCalls _ _ _ _ _ _ _ _ _ _).run_length score

/-- The retained record supplies the nominal point and original seed, including rejection. -/
theorem coarseAuxSlice_record (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))
    {r : CoarseAuxRecord J ι}
    (hrecord : (coarseAuxRecords k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))[l.val]? = some r) :
    coarseAuxSlice k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      scoreEvent score ⟨s+3*h,r.2.1⟩ :: momentProbeEvents score (s+3*h) r.2.1 eps J r.2.2.1 := by
  have he := coarseAuxRecord_actual_slot hJ s h Cstar eps L ell score z g0 g1 gs k l w hr
  rw [hrecord] at he
  cases Option.some.inj he
  rw [coarseAuxSlice_actual hJ s h Cstar eps L ell score z g0 g1 gs k l w hr,
    coarseAuxTestProgram, run_map, run_momentProgram]
  rfl

theorem coarseAuxSlice_evaluations (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))
    {r : CoarseAuxRecord J ι}
    (hrecord : (coarseAuxRecords k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))[l.val]? = some r) :
    r.2.2.2.evaluations =
      (coarseAuxSlice k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)).map Prod.fst := by
  have he := coarseAuxRecord_actual_slot hJ s h Cstar eps L ell score z g0 g1 gs k l w hr
  rw [hrecord] at he
  cases Option.some.inj he
  rw [coarseAuxSlice_actual hJ s h Cstar eps L ell score z g0 g1 gs k l w hr]
  simp only [coarseAuxTestProgram, run_map]
  simp [coarseAuxPotentialRecord, run_momentProgram, Tests.runExactMoment,
    Tests.runExactMomentCached, momentProbeEvents, scoreEvent, momentProbeQuery, Function.comp_def]

theorem coarseAuxBase_raw_slot (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))
    {r : CoarseAuxRecord J ι}
    (hrecord : (coarseAuxRecords k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))[l.val]? = some r) :
    ((coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.2)[coarseAuxOffset J k.val l.val]? =
      some (scoreEvent score ⟨s+3*h,r.2.1⟩) := by
  have he := congrArg (fun es : List (ScoreEvent ι) => es[0]?)
    (coarseAuxSlice_record hJ s h Cstar eps L ell score z g0 g1 gs k l w hr hrecord)
  rw [coarseAuxSlice, ite_eq_left (show l.val < (coarseAuxRecords k.val _).length from hr),
    List.getElem?_take_of_lt (by omega), List.getElem?_drop] at he
  simpa only [Nat.add_zero, List.getElem?_cons_zero] using he

theorem coarseAuxProbe_raw_slot (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))
    {r : CoarseAuxRecord J ι}
    (hrecord : (coarseAuxRecords k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))[l.val]? = some r)
    (j : Fin J) :
    ((coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.2)[coarseAuxOffset J k.val l.val+1+j.val]? =
      some (scoreEvent score (momentProbeQuery (s+3*h) r.2.1 eps J r.2.2.1 j)) := by
  have he := congrArg (fun es : List (ScoreEvent ι) => es[j.val+1]?)
    (coarseAuxSlice_record hJ s h Cstar eps L ell score z g0 g1 gs k l w hr hrecord)
  rw [coarseAuxSlice, ite_eq_left (show l.val < (coarseAuxRecords k.val _).length from hr),
    List.getElem?_take_of_lt (by omega), List.getElem?_drop] at he
  simpa [momentProbeEvents, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

theorem coarseAuxBaseEvent_record (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))
    {r : CoarseAuxRecord J ι}
    (hrecord : (coarseAuxRecords k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))[l.val]? = some r) :
    coarseAuxBaseEvent k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      scoreEvent score ⟨s+3*h,r.2.1⟩ := by
  rw [coarseAuxBaseEvent, coarseAuxBase_raw_slot hJ s h Cstar eps L ell score z g0 g1 gs k l w hr hrecord]
  rfl

theorem coarseAuxProbeEvent_record (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))
    {r : CoarseAuxRecord J ι}
    (hrecord : (coarseAuxRecords k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))[l.val]? = some r)
    (j : Fin J) :
    coarseAuxProbeEvent k.val l.val j (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      scoreEvent score (momentProbeQuery (s+3*h) r.2.1 eps J r.2.2.1 j) := by
  rw [coarseAuxProbeEvent, coarseAuxProbe_raw_slot hJ s h Cstar eps L ell score z g0 g1 gs k l w hr hrecord j]
  rfl

end SqrtDiffusion.Algorithm.Execution
