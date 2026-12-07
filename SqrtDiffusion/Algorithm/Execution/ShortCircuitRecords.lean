import SqrtDiffusion.Algorithm.Execution.ShortCircuitSequence

/-! # Reached records keep their original order for arbitrary raw replies -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.ScoreProgram
universe u v
variable {ι : Type u} {X : Type v}

theorem untilReject_replies_indexed (accept : X → Bool) (n : ℕ)
    (p : Fin n → ScoreProgram ι X) (P : ℕ → X → Prop)
    (hp : ∀ i x t, Replies (p i) x t → P i.val x)
    {r : Bool × List X} {trace : List (ScoreEvent ι)}
    (hr : Replies (untilReject accept n p) r trace) :
    ∀ j : Fin r.2.length, P j.val (r.2.get j) := by
  induction n generalizing P r trace with
  | zero =>
    obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp hr
    intro j; exact Fin.elim0 j
  | succ n ih =>
    obtain ⟨x, t₀, t₁, h₀, h₁, _⟩ := (replies_bind_iff _ _ _ _).mp hr
    by_cases hx : accept x = true
    · simp only [hx, ite_true] at h₁
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp h₁
      have hit := ih (fun i => p i.succ) (fun k x => P (k + 1) x)
        (fun i x t h => hp i.succ x t h) ht
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact hp 0 x t₀ h₀
      · exact hit k
    · simp only [hx] at h₁
      obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp h₁
      intro j
      refine Fin.cases ?_ (fun k => Fin.elim0 k) j
      exact hp 0 x t₀ h₀

theorem untilReject_replies_forall (accept : X → Bool) (n : ℕ)
    (p : Fin n → ScoreProgram ι X) (P : X → Prop)
    (hp : ∀ i x t, Replies (p i) x t → P x)
    {r : Bool × List X} {trace : List (ScoreEvent ι)}
    (hr : Replies (untilReject accept n p) r trace) :
    ∀ x ∈ r.2, P x := by
  have hi := untilReject_replies_indexed accept n p (fun _ => P) hp hr
  intro x hx
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hx
  rw [← hj]
  exact hi j

end SqrtDiffusion.Algorithm.Execution.ScoreProgram
