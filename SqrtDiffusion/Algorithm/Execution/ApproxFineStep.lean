import SqrtDiffusion.Algorithm.Execution.ApproxCoarseStep

/-! # The fine local step with approximate scores (Algorithm `approximate-fine-step`)

The fine step computes the cached estimate `m̂_s^cache` (the anchor, one score evaluation) and then
`K_Pic` Picard rounds in which every posterior mean estimate is the anchor
`m̂^est = m̂^anc` with one score evaluation (`runEstimate .fine`).  It runs no test and never
returns `Fail`: its result type has no rejecting outcome.  The reverse SDE step is not included.

This is `approxPredictorProgram` with the fine branch.  The statements below specialize the
semantics of `ApproxPicardSemantics.lean`: the returned curve is the retained Picard iteration with
the anchor estimates, the evaluation count is `1 + K_Pic (M N + 1)`, and the second Gaussian of each
estimate is never read.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable {N M : ℕ} (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ)
  (z : EuclideanSpace ℝ ι) (a : ℝ) (K : ℕ)

/-- **Algorithm `approximate-fine-step`, without the reverse SDE step.** -/
def approxFineStepProgram (gc : E × E) (g : ℕ → Fin M → Fin (N + 1) → E × E) :
    ScoreProgram ι (Oracle.EstimateRun (ι := ι) × ApproxStored N M ι) :=
  approxPredictorProgram hN s mesh z .fine a gc g K

/-- The fine step costs exactly `1 + K_Pic (M N + 1)` score evaluations (one per estimate). -/
theorem approxFineStepProgram_exactCalls (hM : 0 < M) (gc : E × E)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) :
    ExactCalls (1 + K * (M * N + 1)) (approxFineStepProgram hN s mesh z a K gc g) := by
  unfold approxFineStepProgram
  simpa [approxBranchCount] using approxPredictorProgram_exactCalls hN s mesh z .fine a hM gc g K

theorem approxFineStep_run_length (hM : 0 < M) (score : ℝ → E → E) (gc : E × E)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) :
    (run score (approxFineStepProgram hN s mesh z a K gc g)).2.length = 1 + K * (M * N + 1) :=
  (approxFineStepProgram_exactCalls hN s mesh z a K hM gc g).run_length score

/-- The interpreted fine step: the cache is the anchor estimate at `(s, z)`, and the stored curve is
the recurrence with fine nodal estimates. -/
theorem run_approxFineStepProgram (score : ℝ → E → E) (gc : E × E)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) :
    (run score (approxFineStepProgram hN s mesh z a K gc g)).1.1.value =
      Oracle.anchorEstimate (Oracle.normalizedField score) s a z gc.1 := by
  unfold approxFineStepProgram
  rw [run_approxPredictorProgram_cache]
  rfl

/-- The fine estimate ignores the second Gaussian, so the fine round program does too. -/
theorem approxSlotProgram_fine_congr (mesh' : Fin (M + 1) → ℝ) (hmesh : mesh' = mesh)
    (m : E) (previous : ApproxStored N M ι) (g g' : E × E) (hg : g.1 = g'.1) (i : Fin M)
    (j : Fin (N + 1)) :
    approxSlotProgram hN s mesh z m .fine a previous g i j =
      approxSlotProgram hN s mesh' z m .fine a previous g' i j := by
  subst hmesh
  unfold approxSlotProgram
  split_ifs
  · rfl
  · rw [hg]
    rfl

theorem approxFineStepProgram_ignores_second_draws (gc gc' : E × E)
    (g g' : ℕ → Fin M → Fin (N + 1) → E × E) (hgc : gc.1 = gc'.1)
    (hg : ∀ k i j, (g k i j).1 = (g' k i j).1) :
    approxFineStepProgram hN s mesh z a K gc g = approxFineStepProgram hN s mesh z a K gc' g' := by
  unfold approxFineStepProgram approxPredictorProgram
  have hc : approxEstimateProgram .fine s a z gc.1 gc.2 =
      approxEstimateProgram .fine s a z gc'.1 gc'.2 := by
    rw [hgc]
    rfl
  rw [hc]
  congr 1
  funext cache
  congr 1
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [approxIterationsProgram]
    rw [ih]
    congr 1
    funext previous
    unfold approxRoundProgram approxRoundDataProgram
    congr 3
    funext i
    congr 1
    funext j
    exact approxSlotProgram_fine_congr hN s mesh z a mesh rfl _ previous _ _ (hg K i j) i j

end SqrtDiffusion.Algorithm.Execution
