import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySlots

/-! # Earlier-only auxiliary reach and indexed retained records -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h Cstar eps L ell : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

theorem coarseAuxRecords_actual (k : Fin J) (w : H)
    (hk : coarsePicardReach k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)) :
    coarseAuxRecords k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      (coarsePotentialRoundRecord hJ s h Cstar (z w) (Oracle.normalizedField score s (z w))
        eps L score (gs w) none k).2.2 := by
  unfold coarseAuxRecords coarsePicardRecords coarseScoreRecord
  rw [run_coarsePrecorrector_record_slot hJ s h Cstar (z w) eps L score ell (g0 w) (g1 w) (gs w) k hk]
  rfl

theorem coarseAuxReach_actual_row_iff (k : Fin J) (l : ℕ) (w : H) :
    coarseAuxReach k.val l (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) ↔
      coarsePicardReach k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) ∧
        l < (coarsePotentialRoundRecord hJ s h Cstar (z w) (Oracle.normalizedField score s (z w))
          eps L score (gs w) none k).2.2.length := by
  constructor
  · intro hr
    have hk := coarseAuxReach_row _ _ _ hr
    refine ⟨hk, ?_⟩
    change l < (coarseAuxRecords k.val _).length at hr
    rwa [coarseAuxRecords_actual hJ s h Cstar eps L ell score z g0 g1 gs k w hk] at hr
  · rintro ⟨hk, hl⟩
    change l < (coarseAuxRecords k.val _).length
    rwa [coarseAuxRecords_actual hJ s h Cstar eps L ell score z g0 g1 gs k w hk]

theorem coarseAuxReach_actual_iff (k : Fin J) (l : Fin (2*J^2)) (w : H) :
    coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) ↔
      (run score (coarsePrefixProgram s h (z w) eps L ell J (g0 w) (g1 w))).1.isReady = true ∧
      (∀ i : Fin J, i.val < k.val →
        (coarsePotentialRoundRecord hJ s h Cstar (z w) (Oracle.normalizedField score s (z w))
          eps L score (gs w) none i).2.1 = true) ∧
      (∀ i : Fin (2*J^2), i.val < l.val →
        coarseAuxAccept L (coarseAuxPotentialRecord hJ s h Cstar (z w)
          (Oracle.normalizedField score s (z w)) eps
          (coarsePotentialRoundRecord hJ s h Cstar (z w) (Oracle.normalizedField score s (z w))
            eps L score (gs w) none k).1 (gs w k) score ((coarseAuxOrdinal J).symm i)) = true) := by
  rw [coarseAuxReach_actual_row_iff, coarsePicardReach_actual_iff]
  simp only [coarsePotentialRoundRecord, coarseAuxBlockProgram,
    run_untilReject_reached_iff, run_coarseAuxTest_value, k.isLt, l.isLt, true_and, and_assoc]

theorem coarseAuxRecord_actual_slot (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hr : coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)) :
    (coarseAuxRecords k.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w))[l.val]? =
      some (coarseAuxPotentialRecord hJ s h Cstar (z w) (Oracle.normalizedField score s (z w)) eps
        (coarsePotentialRoundRecord hJ s h Cstar (z w) (Oracle.normalizedField score s (z w))
          eps L score (gs w) none k).1 (gs w k) score ((coarseAuxOrdinal J).symm l)) := by
  obtain ⟨hk, hl⟩ := (coarseAuxReach_actual_row_iff hJ s h Cstar eps L ell score z g0 g1 gs k l.val w).mp hr
  rw [coarseAuxRecords_actual hJ s h Cstar eps L ell score z g0 g1 gs k w hk]
  exact (run_untilReject_record_slot score (coarseAuxAccept L) (2*J^2) _ l hl).trans
    (congrArg some (run_coarseAuxTest_value hJ s h Cstar (z w)
      (Oracle.normalizedField score s (z w)) eps _ (gs w k) score _))

/-- The current array may change freely: only strictly earlier slots affect reach. -/
theorem coarseAuxReach_seed_congr (gs' : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
    (k : Fin J) (l : Fin (2*J^2)) (w : H)
    (hprior : ∀ i : Fin J, i.val < k.val → gs w i = gs' w i)
    (hwithin : ∀ i : Fin (2*J^2), i.val < l.val →
      gs w k ((coarseAuxOrdinal J).symm i) = gs' w k ((coarseAuxOrdinal J).symm i)) :
    coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) ↔
      coarseAuxReach k.val l.val (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs' w) := by
  rw [coarseAuxReach_actual_iff, coarseAuxReach_actual_iff]
  apply and_congr Iff.rfl
  apply and_congr
  · exact forall_congr' fun i => forall_congr' fun hi => by
      simp only [coarsePotentialRoundRecord, hprior i hi]
  · exact forall_congr' fun i => forall_congr' fun hi => by
      simp only [coarsePotentialRoundRecord, coarseAuxPotentialRecord, hwithin i hi]

end SqrtDiffusion.Algorithm.Execution
