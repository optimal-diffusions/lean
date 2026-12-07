import SqrtDiffusion.Algorithm.Execution.ScoreExecution

/-! # Ordered finite instruction arrays -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.ScoreProgram
universe u v
variable {ι : Type u} {X : Type v}
local notation "E" => EuclideanSpace ℝ ι

/-- Sequence in increasing Fin order, keeping the actual returned values. -/
def sequence : (n : ℕ) → (Fin n → ScoreProgram ι X) → ScoreProgram ι (Fin n → X)
  | 0, _ => .done Fin.elim0
  | n + 1, p => (p 0).bind fun head =>
      (sequence n (fun i => p i.succ)).map (fun (tail : Fin n → X) (i : Fin (n + 1)) => Fin.cases (motive := fun _ => X) head tail i)

theorem run_sequence (score : ℝ → E → E) (n : ℕ) (p : Fin n → ScoreProgram ι X) :
    run score (sequence n p) =
      ((fun i => (run score (p i)).1), (List.ofFn (fun i => (run score (p i)).2)).flatten) := by
  induction n with
  | zero =>
    simp only [sequence, run, List.ofFn_zero, List.flatten_nil, Prod.mk.injEq, and_true]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [sequence, run_bind, run_map, ih]
    simp only [List.ofFn_succ, List.flatten_cons]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem exactCalls_sequence (n m : ℕ) (p : Fin n → ScoreProgram ι X)
    (h : ∀ i, ExactCalls m (p i)) : ExactCalls (n * m) (sequence n p) := by
  induction n with
  | zero => simpa [sequence] using ExactCalls.done (Fin.elim0 : Fin 0 → X)
  | succ n ih =>
    have ht := ih (fun i => p i.succ) (fun i => h i.succ)
    have hb := (h 0).bind (fun head => (sequence n (fun i => p i.succ)).map (fun (tail : Fin n → X) (i : Fin (n + 1)) => Fin.cases (motive := fun _ => X) head tail i))
      (fun head => ht.map (fun (tail : Fin n → X) (i : Fin (n + 1)) => Fin.cases (motive := fun _ => X) head tail i))
    simpa [sequence, Nat.add_mul, Nat.add_comm] using hb

end SqrtDiffusion.Algorithm.Execution.ScoreProgram
