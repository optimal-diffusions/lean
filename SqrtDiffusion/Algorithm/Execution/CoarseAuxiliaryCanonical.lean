import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryRawSlots
import SqrtDiffusion.Algorithm.Execution.CanonicalAuxiliaryPerturbation

/-! # The actual indexed auxiliary record is the canonical old-array point

The complete test, original seed and raw base/probe answers are retained. The
canonical map identity concerns the nominal base; probes retain their displacement. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram MeasureTheory
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar eps L ell : ℝ)

omit H in
theorem coarsePotentialRoundRecord_values_canonical (z : EuclideanSpace ℝ ι)
    (gs : Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (k : Fin J) :
    (coarsePotentialRoundRecord hJ s h Cstar z (Oracle.normalizedField (exactVarianceScore prior) s z)
      eps L (exactVarianceScore prior) gs none k).1 = coarsePotentialValues hJ prior s h z k := by
  rw [normalizedField_exactVarianceScore]
  unfold coarsePotentialRoundRecord coarsePotentialValues
  dsimp only
  have ha := coarseStoredAdvance_recurrence hJ s h z (Channel.posteriorMean prior s z)
    (exactVarianceScore prior) k.val 0
  exact congrArg (coarseRoundValues hJ s h z (Channel.posteriorMean prior s z) (exactVarianceScore prior))
    (by simpa only [Nat.zero_add, coarseStoredRecurrence] using ha)

variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

theorem coarseAuxRecord_canonical_slot (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    let a := (coarseAuxOrdinal J).symm l
    let x := coarsePotentialPoint hJ prior s h Cstar (z w) (k,a)
    (coarseAuxRecords k.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))[l.val]? =
      some (a, x, gs w k a, Tests.exactMomentTestRun prior s (Real.exp (3*h)) (z w) x eps J (gs w k a)) := by
  dsimp only
  rw [coarseAuxRecord_actual_slot hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs k l w hr]
  simp only [coarseAuxPotentialRecord]
  rw [coarsePotentialRoundRecord_values_canonical]
  simp only [normalizedField_exactVarianceScore, coarsePotentialPoint, Tests.exactMomentTestRun, Real.log_exp]

theorem coarseAuxBase_raw_canonical (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    ((coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w).2.2)[coarseAuxOffset J k.val l.val]? =
      some (scoreEvent (exactVarianceScore prior) ⟨s+3*h,
        coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l)⟩) :=
  coarseAuxBase_raw_slot hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs k l w hr
    (coarseAuxRecord_canonical_slot prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr)

theorem coarseAuxProbe_raw_canonical (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) (j : Fin J) :
    ((coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w).2.2)[coarseAuxOffset J k.val l.val+1+j.val]? =
      some (scoreEvent (exactVarianceScore prior) (momentProbeQuery (s+3*h)
        (coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l)) eps J
          (gs w k ((coarseAuxOrdinal J).symm l)) j)) :=
  coarseAuxProbe_raw_slot hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs k l w hr
    (coarseAuxRecord_canonical_slot prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr) j

theorem coarseAuxBaseEvent_canonical (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    coarseAuxBaseEvent k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w) =
      scoreEvent (exactVarianceScore prior) ⟨s+3*h,
        coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l)⟩ :=
  coarseAuxBaseEvent_record hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs k l w hr
    (coarseAuxRecord_canonical_slot prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr)

theorem coarseAuxProbeEvent_canonical (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) (j : Fin J) :
    coarseAuxProbeEvent k.val l.val j (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w) =
      scoreEvent (exactVarianceScore prior) (momentProbeQuery (s+3*h)
        (coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l)) eps J
          (gs w k ((coarseAuxOrdinal J).symm l)) j) :=
  coarseAuxProbeEvent_record hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs k l w hr
    (coarseAuxRecord_canonical_slot prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr) j

theorem coarseAuxBaseEvent_point (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    (coarseAuxBaseEvent k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)).1.point =
      coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l) := by
  rw [coarseAuxBaseEvent_canonical prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr]
  rfl

theorem coarseAuxBaseEvent_time (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    (coarseAuxBaseEvent k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)).1.time = s+3*h := by
  rw [coarseAuxBaseEvent_canonical prior hJ s h Cstar eps L ell z g0 g1 gs k l w hr]
  rfl

section Measurable
variable [MeasurableSpace H]
omit [Fintype ι] in
theorem measurable_coarseAuxBasePoint (k l : ℕ) :
    Measurable (fun r : CoarseEulerRecord H J ι => (coarseAuxBaseEvent k l r).1.point) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time,q.point)) := comap_measurable _
  exact (hq.comp (measurable_coarseAuxBaseEvent k l).fst).snd

omit [Fintype ι] in
theorem measurable_coarseAuxBaseTime (k l : ℕ) :
    Measurable (fun r : CoarseEulerRecord H J ι => (coarseAuxBaseEvent k l r).1.time) := by
  have hq : Measurable (fun q : Oracle.ScoreEvaluation (ι := ι) => (q.time,q.point)) := comap_measurable _
  exact (hq.comp (measurable_coarseAuxBaseEvent k l).fst).fst
end Measurable

end SqrtDiffusion.Algorithm.Execution
