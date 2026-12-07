import SqrtDiffusion.Algorithm.Execution.CoarseQueryDomain
import SqrtDiffusion.Algorithm.Execution.FineEulerObservation

/-! # The first complete coarse score row survives every auxiliary outcome -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (eps L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem coarseRoundEvents_length (previous : CoarseStored J ι) :
    (coarseRoundEvents hJ s h z m score previous).length = J ^ 2 := by
  simp [coarseRoundEvents, List.length_flatten, List.map_ofFn, List.sum_ofFn, pow_two]

theorem coarseLoop_firstRow (n : ℕ)
    (gs : Fin (n+1) → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
    (previous : CoarseStored J ι) :
    ((run score (coarseLoopProgram hJ s h Cstar z m eps L (n+1) gs previous)).2).take (J^2) =
      coarseRoundEvents hJ s h z m score previous := by
  rw [run_coarseLoop_succ]
  dsimp only
  split <;> rw [← coarseRoundEvents_length hJ s h z m score previous, List.take_left]

variable (ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι)
variable (gs : Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

omit m in
theorem coarsePrecorrector_firstRow_slice
    (hr : (run score (coarsePrefixProgram s h z eps L ell J g0 g1)).1.isReady = true) :
    ((run score (coarsePrecorrectorProgram hJ s h Cstar z eps L ell g0 g1 gs)).2.drop
      (2+2*J)).take (J^2) =
      coarseRoundEvents hJ s h z (Oracle.normalizedField score s z) score none := by
  have hp : (run score (coarsePrefixProgram s h z eps L ell J g0 g1)).2.length = 2+2*J := by
    rw [coarsePrefix_run_count]
    exact CoarsePrefixResult.queryCount_of_ready _ hr
  rw [run_coarsePrecorrectorProgram]
  dsimp only
  rw [ite_eq_left hr, ← hp, List.drop_left]
  cases J with
  | zero => omega
  | succ n => rw [coarseLoop_firstRow, run_coarsePrefix_cache]

end SqrtDiffusion.Algorithm.Execution
