import SqrtDiffusion.Algorithm.Execution.ShortCircuitSequence

/-! # Changing programs beyond the reached prefix cannot affect the returned record or trace -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.ScoreProgram
universe u v
variable {ι : Type u} {X : Type v}
local notation "E" => EuclideanSpace ℝ ι

theorem run_untilReject_congr_reached (score : ℝ → E → E) (accept : X → Bool)
    (n : ℕ) (p q : Fin n → ScoreProgram ι X)
    (he : ∀ i : Fin n, i.val < (run score (untilReject accept n p)).1.2.length →
      run score (p i) = run score (q i)) :
    run score (untilReject accept n p) = run score (untilReject accept n q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : run score (p 0) = run score (q 0) := he 0 (by
      rw [run_untilReject_succ]
      dsimp only
      split <;> simp)
    rw [run_untilReject_succ, run_untilReject_succ, ← hh]
    dsimp only
    split
    · rename_i ha
      have ht := ih (fun i => p i.succ) (fun i => q i.succ) (by
        intro i hi
        apply he i.succ
        rw [run_untilReject_succ]
        simp only [ha, ite_true, List.length_cons, Fin.val_succ]
        omega)
      rw [ht]
    · rfl

end SqrtDiffusion.Algorithm.Execution.ScoreProgram
