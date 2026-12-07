import SqrtDiffusion.Algorithm.Execution.CoarseReachedRounds
import SqrtDiffusion.Algorithm.Execution.ShortCircuitNoninterference
import SqrtDiffusion.Algorithm.Execution.CoarsePrefixDecisions

/-! # Unused Gaussian suffixes do not affect full returned data or the physical trace -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (δ L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem run_coarseAuxBlock_congr_reached (values : CoarseArray J ι)
    (gs gs' : Posterior.HullIndex J → Fin J → E)
    (hg : ∀ k, (coarseAuxOrdinal J k).val <
      (run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs)).1.2.length → gs k = gs' k) :
    run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs) =
      run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs') := by
  apply run_untilReject_congr_reached
  intro i hi
  dsimp only
  rw [hg ((coarseAuxOrdinal J).symm i) (by simpa [coarseAuxBlockProgram] using hi)]

/-- Agreement is required only at the auxiliary coordinates present in each reached round. -/
theorem run_coarseLoop_congr_reached (n : ℕ)
    (gs gs' : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι)
    (hg : ∀ (i : Fin n) (rr : CoarseRoundRecord J ι),
      (run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).1.2.2[i.val]? = some rr →
      ∀ k, (coarseAuxOrdinal J k).val < rr.2.2.length → gs i k = gs' i k) :
    run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous) =
      run score (coarseLoopProgram hJ s h Cstar z m δ L n gs' previous) := by
  induction n generalizing previous with
  | zero => rfl
  | succ n ih =>
    let values := coarseRoundValues hJ s h z m score previous
    let block := run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values (gs 0))
    have hhead : (run score (coarseLoopProgram hJ s h Cstar z m δ L (n + 1) gs previous)).1.2.2[0]? =
        some (values, block.1) := by
      rw [run_coarseLoop_succ]
      dsimp only
      split <;> rfl
    have hb := run_coarseAuxBlock_congr_reached hJ s h Cstar z m δ L score values (gs 0) (gs' 0)
      (hg 0 (values, block.1) hhead)
    rw [run_coarseLoop_succ, run_coarseLoop_succ]
    dsimp only
    rw [← hb]
    change (if block.1.1 then _ else _) = (if block.1.1 then _ else _)
    split
    · rename_i ha
      have ht := ih (fun i => gs i.succ) (fun i => gs' i.succ) (some values) (by
        intro i rr hrr k hk
        apply hg i.succ rr ?_ k hk
        rw [run_coarseLoop_succ]
        simp only [show (run score (coarseAuxBlockProgram hJ s h Cstar z m δ L
          (coarseRoundValues hJ s h z m score previous) (gs 0))).1.1 = true from ha,
          ite_true, Fin.val_succ, List.getElem?_cons_succ]
        exact hrr)
      rw [ht]
    · rfl

omit hJ Cstar m in
theorem run_coarsePrefix_congr_reached (ell : ℝ) (g0 g1 g1' : Fin J → E)
    (hg : (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1.startPassed = true → g1 = g1') :
    run score (coarsePrefixProgram s h z δ L ell J g0 g1) =
      run score (coarsePrefixProgram s h z δ L ell J g0 g1') := by
  by_cases ha : (prefixBaseline score s z δ J g0).momentStatistic ≤ L
  · rw [hg ((prefix_flags score s h z δ L ell J g0 g1).1.mpr ha)]
  · simp only [run_coarsePrefixProgram, ha, ite_false]

omit m in
/-- Full data and raw physical answers depend on precisely the arrays actually consumed. -/
theorem run_coarsePrecorrector_congr_reached (ell : ℝ) (g0 g1 g1' : Fin J → E)
    (gs gs' : Fin J → Posterior.HullIndex J → Fin J → E)
    (hg1 : (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1.startPassed = true → g1 = g1')
    (hgs : ∀ (i : Fin J) (rr : CoarseRoundRecord J ι),
      (run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs)).1.2.2.2.2[i.val]? = some rr →
      ∀ k, (coarseAuxOrdinal J k).val < rr.2.2.length → gs i k = gs' i k) :
    run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs) =
      run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1' gs') := by
  have hp := run_coarsePrefix_congr_reached s h z δ L score ell g0 g1 g1' hg1
  have hseed : (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1.usedSeeds g0 g1 =
      (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1.usedSeeds g0 g1' := by
    unfold CoarsePrefixResult.usedSeeds
    split
    · rename_i ha
      rw [hg1 ha]
    · rfl
  rw [run_coarsePrecorrectorProgram, run_coarsePrecorrectorProgram, ← hp]
  dsimp only
  rw [hseed]
  split
  · rename_i ha
    have ht := run_coarseLoop_congr_reached hJ s h Cstar z
      (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1.cache δ L score J gs gs' none (by
        intro i rr hrr k hk
        apply hgs i rr ?_ k hk
        rw [run_coarsePrecorrectorProgram]
        simp only [ha, ite_true]
        exact hrr)
    rw [ht]
  · rfl

end SqrtDiffusion.Algorithm.Execution
