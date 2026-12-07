import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryTotalKL

/-! # Accepted earlier slots force actual row reach

No current-row acceptance or future moment event is used. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Posterior
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L D (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
include hg

theorem coarseTrajectory_earlier_block_pass (k : Fin J) (hk : k.val<m) :
    (coarsePotentialRoundRecord hJ s h Cstar (z w)
      (Oracle.normalizedField (exactVarianceScore prior) s (z w)) eps L
      (exactVarianceScore prior) (gs w) none k).2.1 = true := by
  let score := exactVarianceScore prior
  let mean := Oracle.normalizedField score s (z w)
  let values := (coarsePotentialRoundRecord hJ s h Cstar (z w) mean eps L score (gs w) none k).1
  let block := coarseAuxBlockProgram hJ s h Cstar (z w) mean eps L values (gs w k)
  have hzero := (hg.2.2.2.2 k hk ⟨0,by nlinarith [sq_nonneg (J:ℤ)]⟩).1
  have hr := coarseAuxCertifiedSlot_reach prior s h eps L (z w) k.val 0 _ hzero
  have hrow := coarseAuxReach_row _ _ _ hr
  have he := coarseAuxRecords_actual hJ s h Cstar eps L (1/b) score z g0 g1 gs k w hrow
  change coarseAuxRecords k.val _ = (run score block).1.2 at he
  have hlen := (coarseAuxBlockProgram_replies_count hJ s h Cstar (z w) mean eps L values (gs w k)
    (run_replies score block)).2.1
  change (run score block).1.1 = true
  apply (untilReject_replies_pass_iff (coarseAuxAccept L) (2*J^2) _ (run_replies score block)).mpr
  intro a ha
  obtain ⟨n,hn,helem⟩ := List.mem_iff_getElem.mp ha
  have hc := (hg.2.2.2.2 k hk ⟨n,hn.trans_le hlen⟩).1
  obtain ⟨a',ha',haL,_⟩ := hc
  rw [he,List.getElem?_eq_getElem hn,helem] at ha'
  have haa : a=a' := Option.some.inj ha'
  subst a'
  exact decide_eq_true haL

/-- The next row executes on G_m whenever m is an actual score-row index. -/
theorem coarseTrajectory_prefix_reaches (hm : m<J) :
    coarsePicardReach m (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w) := by
  apply (coarsePicardReach_actual_iff hJ s h Cstar eps L (1/b) (exactVarianceScore prior)
    z g0 g1 gs m w).mpr
  have hp := hg.1
  rw [coarseScoreRecord_prefix] at hp
  exact ⟨hm,hp,fun k hk => coarseTrajectory_earlier_block_pass prior hJ s h Cstar eps L b D z g0 g1 gs w m hg k hk⟩

/-- In particular, a current rejection cannot erase the J² already executed nodal calls. -/
theorem coarseTrajectory_prefix_row_length (hm : m<J) :
    (coarsePicardRow m (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w)).length = J^2 :=
  coarsePicardRow_length hJ s h Cstar eps L (1/b) (exactVarianceScore prior) z g0 g1 gs m w
    (coarseTrajectory_prefix_reaches prior hJ s h Cstar eps L b D z g0 g1 gs w m hg hm)
end SqrtDiffusion.Algorithm.Execution
