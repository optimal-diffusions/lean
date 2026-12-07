import SqrtDiffusion.Algorithm.Execution.CoarseCertificateSlots

/-! # Actual earlier acceptance and prepared acceptance

Reaching certifies only strictly earlier decisions. A current rejecting test is
still recorded, and no statement below infers its acceptance from reaching. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2≤J) (s h Cstar eps L ell : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

theorem coarseAux_earlier_slot_accepted (k : Fin J) (i l : Fin (2*J^2)) (w : H)
    (hil : i.val<l.val)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)) :
    ∃ a, (coarseAuxRecords k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))[i.val]? = some a ∧
      a.2.2.2.momentStatistic ≤ L := by
  have hrs := (coarseAuxReach_actual_iff hJ s h Cstar eps L ell score z g0 g1 gs k l w).mp hr
  have hri := (coarseAuxReach_actual_iff hJ s h Cstar eps L ell score z g0 g1 gs k i w).mpr
    ⟨hrs.1, hrs.2.1, fun j hj => hrs.2.2 j (hj.trans hil)⟩
  refine ⟨_, coarseAuxRecord_actual_slot hJ s h Cstar eps L ell score z g0 g1 gs k i w hri, ?_⟩
  simpa only [coarseAuxAccept, decide_eq_true_eq] using hrs.2.2 i hil

theorem coarseAux_prepared_slot_accepted (k l : ℕ) (w : H)
    {a : CoarseAuxRecord J ι}
    (ha : (coarseAuxRecords k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))[l]? = some a)
    (hp : (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.2.2.1 = true) :
    a.2.2.2.momentStatistic ≤ L := by
  obtain ⟨rr,hrr,har⟩ := coarseAuxSlot_round_mem k l _ ha
  have hf := (run_coarsePrecorrector_pass_iff hJ s h Cstar (z w) eps L score ell (g0 w) (g1 w) (gs w)).mp hp
  exact of_decide_eq_true (hf.2 rr hrr a har)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

omit score in
theorem coarseAux_prepared_zeroJoint_slot (k l : ℕ) (w : H)
    {a : CoarseAuxRecord J ι}
    (ha : (coarseAuxRecords k (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))[l]? = some a)
    (hp : (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w).2.1.2.2.1 = true)
    (hg : observedJointCount prior (z w) (coarseJointObservations s h eps (z w)
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w).2.1) = 0) :
    CoarseAuxCertifiedSlot prior s h eps L (z w) k l
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w) :=
  coarseAuxSlot_of_zeroJoint prior s h eps L (z w) k l _ ha hg
    (coarseAux_prepared_slot_accepted hJ s h Cstar eps L ell (exactVarianceScore prior) z g0 g1 gs k l w ha hp)

omit score in
theorem coarseAux_earlier_jointGood_slot (k : Fin J) (i l : Fin (2*J^2)) (w : H)
    (hil : i.val<l.val)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))
    {a : CoarseAuxRecord J ι}
    (ha : (coarseAuxRecords k.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))[i.val]? = some a)
    (hg : ¬ObservedMomentJointBad prior (z w) (coarseAuxJointObservation s h eps a)) :
    CoarseAuxCertifiedSlot prior s h eps L (z w) k.val i.val
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w) := by
  obtain ⟨b,hb,haccept⟩ := coarseAux_earlier_slot_accepted hJ s h Cstar eps L ell
    (exactVarianceScore prior) z g0 g1 gs k i l w hil hr
  have he : b=a := Option.some.inj (hb.symm.trans ha)
  subst b
  exact ⟨a,ha,haccept,hg⟩

omit score in
theorem coarseAux_earlier_zeroJoint_slot (k : Fin J) (i l : Fin (2*J^2)) (w : H)
    (hil : i.val<l.val)
    (hr : coarseAuxReach k.val l.val (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))
    (hg : observedJointCount prior (z w) (coarseJointObservations s h eps (z w)
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w).2.1) = 0) :
    CoarseAuxCertifiedSlot prior s h eps L (z w) k.val i.val
      (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w) := by
  obtain ⟨a,ha,haccept⟩ := coarseAux_earlier_slot_accepted hJ s h Cstar eps L ell
    (exactVarianceScore prior) z g0 g1 gs k i l w hil hr
  exact coarseAuxSlot_of_zeroJoint prior s h eps L (z w) k.val i.val _ ha hg haccept

end SqrtDiffusion.Algorithm.Execution
