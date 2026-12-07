import SqrtDiffusion.Algorithm.Execution.CoarseReachedRounds
import SqrtDiffusion.Algorithm.Execution.CoarseFirstRowSemantics

/-! # Earlier-only reach criterion for each actual coarse row -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (eps L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem coarseLoop_row_reached_iff (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
    (previous : CoarseStored J ι) (k : ℕ) :
    k < (run score (coarseLoopProgram hJ s h Cstar z m eps L n gs previous)).1.2.2.length ↔
      k < n ∧ ∀ i : Fin n, i.val < k →
        (coarsePotentialRoundRecord hJ s h Cstar z m eps L score gs previous i).2.1 = true := by
  induction n generalizing previous k with
  | zero => simp [coarseLoopProgram, run]
  | succ n ih =>
    rw [run_coarseLoop_succ]
    dsimp only
    split
    · rename_i ha
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff]
        rw [ih]
        constructor
        · rintro ⟨hk, hi⟩
          refine ⟨hk, ?_⟩
          intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · intro _
            exact ha
          · intro hki
            exact hi i (by simpa using hki)
        · rintro ⟨hk, hi⟩
          refine ⟨hk, fun i hki => ?_⟩
          exact hi i.succ (by simpa using hki)
    · rename_i ha
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.length_singleton, Nat.succ_lt_succ_iff, Nat.not_lt_zero, false_iff, not_and]
        intro _ hi
        exact ha (hi 0 (by simp))

/-- Earlier original seed blocks determine reaching; no conditional independence is inferred. -/
theorem coarseLoop_row_reached_seed_congr (n k : ℕ)
    (gs gs' : Fin n → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
    (previous : CoarseStored J ι) (he : ∀ i : Fin n, i.val < k → gs i = gs' i) :
    (k < (run score (coarseLoopProgram hJ s h Cstar z m eps L n gs previous)).1.2.2.length) ↔
      k < (run score (coarseLoopProgram hJ s h Cstar z m eps L n gs' previous)).1.2.2.length := by
  rw [coarseLoop_row_reached_iff, coarseLoop_row_reached_iff]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp only [coarsePotentialRoundRecord, he i hi]

end SqrtDiffusion.Algorithm.Execution
