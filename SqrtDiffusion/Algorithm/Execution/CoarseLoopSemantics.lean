import SqrtDiffusion.Algorithm.Execution.CoarsePreparedCount

/-! # Concrete interpreted coarse-loop chronology and stored-array semantics -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (δ L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem run_coarseLoop_succ (n : ℕ)
    (gs : Fin (n + 1) → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι) :
    run score (coarseLoopProgram hJ s h Cstar z m δ L (n + 1) gs previous) =
      let values := coarseRoundValues hJ s h z m score previous
      let nodal := coarseRoundEvents hJ s h z m score previous
      let block := run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values (gs 0))
      if block.1.1 then
        let tail := run score (coarseLoopProgram hJ s h Cstar z m δ L n (fun i => gs i.succ) (some values))
        ((tail.1.1, tail.1.2.1, (values, block.1) :: tail.1.2.2), nodal ++ (block.2 ++ tail.2))
      else ((false, some values, [(values, block.1)]), nodal ++ block.2) := by
  simp only [coarseLoopProgram, run_bind, run_coarseRoundProgram]
  split <;> simp only [run_map, run, List.append_nil]

/-- Mathematical advance from a supplied stored curve, used only to identify reached arrays. -/
def coarseStoredAdvance : ℕ → CoarseStored J ι → CoarseStored J ι
  | 0, previous => previous
  | n + 1, previous => coarseStoredAdvance n (some (coarseRoundValues hJ s h z m score previous))

theorem coarseStoredAdvance_recurrence (n K : ℕ) :
    coarseStoredAdvance hJ s h z m score n (coarseStoredRecurrence hJ s h z m score K) =
      coarseStoredRecurrence hJ s h z m score (K + n) := by
  induction n generalizing K with
  | zero => simp [coarseStoredAdvance]
  | succ n ih =>
    change coarseStoredAdvance hJ s h z m score n (coarseStoredRecurrence hJ s h z m score (K + 1)) = _
    rw [ih]
    congr 1
    omega

/-- On every fixed-score outcome the stored candidate is exactly the number of executed updates. -/
theorem run_coarseLoop_candidate (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι) :
    let r := (run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).1
    r.2.1 = coarseStoredAdvance hJ s h z m score r.2.2.length previous := by
  induction n generalizing previous with
  | zero => rfl
  | succ n ih =>
    rw [run_coarseLoop_succ]
    dsimp only
    split
    · simp only [List.length_cons, coarseStoredAdvance]
      exact ih _ _
    · rfl

theorem run_coarseLoop_prepared (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι)
    (hp : (run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).1.1 = true) :
    (run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).1.2.1 =
      coarseStoredAdvance hJ s h z m score n previous := by
  have hl := ((coarseLoopProgram_replies_count hJ s h Cstar z m δ L n gs previous
    (run_replies score _)).2.2 hp).2
  simpa only [hl] using run_coarseLoop_candidate hJ s h Cstar z m δ L score n gs previous

end SqrtDiffusion.Algorithm.Execution
