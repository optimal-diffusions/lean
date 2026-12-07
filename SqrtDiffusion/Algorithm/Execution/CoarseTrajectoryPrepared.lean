import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryReach
import SqrtDiffusion.Algorithm.Execution.CoarsePicardCanonical

/-! # Full finite certificates imply the literal prepared flag and returned curve

All actual blocks are accepted because G_J certifies every original slot.
The prepared flag is derived, never assumed as an extra source hypothesis.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram Posterior Predictor
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L D (z w) J
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
include hg

theorem coarseTrajectory_prepared :
    (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w).2.1.2.2.1=true := by
  apply (run_coarsePrecorrector_pass_iff hJ s h Cstar (z w) eps L
    (exactVarianceScore prior) (1/b) (g0 w) (g1 w) (gs w)).mpr
  refine ⟨hg.1,?_⟩
  intro rr hrr a ha
  have hready := hg.1
  rw [coarseScoreRecord_prefix] at hready
  rw [run_coarsePrecorrectorProgram] at hrr
  dsimp only at hrr
  simp only [hready,run_coarsePrefix_cache] at hrr
  obtain ⟨k,rfl⟩ := run_coarseLoop_mem hJ s h Cstar (z w)
    (Oracle.normalizedField (exactVarianceScore prior) s (z w)) eps L (exactVarianceScore prior)
    J (gs w) none hrr
  have hp := coarseTrajectory_earlier_block_pass prior hJ s h Cstar eps L b D
    z g0 g1 gs w J hg k k.isLt
  exact (untilReject_replies_pass_iff (coarseAuxAccept L) (2*J^2) _
    (run_replies (exactVarianceScore prior) (coarseAuxBlockProgram hJ s h Cstar (z w)
      (Oracle.normalizedField (exactVarianceScore prior) s (z w)) eps L
      (coarsePotentialRoundRecord hJ s h Cstar (z w)
        (Oracle.normalizedField (exactVarianceScore prior) s (z w)) eps L
        (exactVarianceScore prior) (gs w) none k).1 (gs w k)))).mp hp a ha

/-- Equality of actual stored evaluation functions, not just a bound on a canonical iterate. -/
theorem coarseTrajectory_returned_curve :
    (fun u => coarseStoredEval hJ s h (z w)
      (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w).2.1.1.cache
      (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w).2.1.2.2.2.1 u) =
    fun u => canonicalCoarsePicard prior hJ s h J u (z w) := by
  funext u
  have hp := coarseTrajectory_prepared prior hJ s h Cstar eps L b D z g0 g1 gs w hg
  have hs := run_coarsePrecorrector_source hJ s h Cstar (z w) eps L (exactVarianceScore prior)
    (1/b) (g0 w) (g1 w) (gs w) u hp
  simpa only [coarseEulerRecord,coarseScoreRecord,normalizedField_exactVarianceScore,canonicalCoarsePicard,directCoarseFieldPredictor,directCoarsePredictor] using hs

end SqrtDiffusion.Algorithm.Execution
