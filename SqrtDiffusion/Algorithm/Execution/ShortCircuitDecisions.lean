import SqrtDiffusion.Algorithm.Execution.ShortCircuitRecords

/-! # Successful short-circuit output exactly means every reached record passed -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.ScoreProgram
universe u v
variable {ι : Type u} {X : Type v}

theorem untilReject_replies_pass_iff (accept : X → Bool) (n : ℕ)
    (p : Fin n → ScoreProgram ι X) {r : Bool × List X} {trace : List (ScoreEvent ι)}
    (hr : Replies (untilReject accept n p) r trace) :
    r.1 = true ↔ ∀ x ∈ r.2, accept x = true := by
  induction n generalizing r trace with
  | zero =>
    obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp hr
    simp
  | succ n ih =>
    obtain ⟨x, t₀, t₁, _, h₁, _⟩ := (replies_bind_iff _ _ _ _).mp hr
    by_cases hx : accept x = true
    · simp only [hx, ite_true] at h₁
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp h₁
      simpa [hx] using ih (fun i => p i.succ) ht
    · simp only [hx] at h₁
      obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp h₁
      simp [hx]

end SqrtDiffusion.Algorithm.Execution.ScoreProgram
