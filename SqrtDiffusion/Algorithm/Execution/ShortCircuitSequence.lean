import SqrtDiffusion.Algorithm.Execution.BoundedScoreExecution

/-! # Ordered finite tests, stopping at the first actual rejected reply -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.ScoreProgram
universe u v
variable {ι : Type u} {X : Type v}
local notation "E" => EuclideanSpace ℝ ι

theorem CallsAtMost.map {n : ℕ} {p : ScoreProgram ι X} (hp : CallsAtMost n p)
    {Y : Type*} (f : X → Y) : CallsAtMost n (p.map f) := by
  simpa only [ScoreProgram.map, Nat.add_zero] using
    hp.bind (fun x => .done (f x)) (fun x => CallsAtMost.done 0 (f x))

/-- The Boolean is true only if the entire supplied finite sequence passed. -/
def untilReject (accept : X → Bool) : (n : ℕ) →
    (Fin n → ScoreProgram ι X) → ScoreProgram ι (Bool × List X)
  | 0, _ => .done (true, [])
  | n + 1, p => (p 0).bind fun x =>
      if accept x then
        (untilReject accept n (fun i => p i.succ)).map fun r => (r.1, x :: r.2)
      else .done (false, [x])

theorem untilReject_atMost (accept : X → Bool) (n m : ℕ)
    (p : Fin n → ScoreProgram ι X) (hp : ∀ i, CallsAtMost m (p i)) :
    CallsAtMost (n * m) (untilReject accept n p) := by
  induction n with
  | zero => exact .done _ _
  | succ n ih =>
    have htail : ∀ x, CallsAtMost (n * m)
        (if accept x then (untilReject accept n (fun i => p i.succ)).map
          (fun r => (r.1, x :: r.2)) else .done (false, [x])) := by
      intro x
      split
      · exact (ih _ (fun i => hp i.succ)).map _
      · exact .done _ _
    simpa only [untilReject, Nat.succ_mul, Nat.add_comm] using (hp 0).bind _ htail

/-- A completed path counts only its actual reached test records. -/
theorem untilReject_replies_count (accept : X → Bool) (n m : ℕ)
    (p : Fin n → ScoreProgram ι X) (hp : ∀ i, ExactCalls m (p i))
    {r : Bool × List X} {trace : List (ScoreEvent ι)}
    (hr : Replies (untilReject accept n p) r trace) :
    trace.length = r.2.length * m ∧ r.2.length ≤ n ∧ (r.1 = true → r.2.length = n) := by
  induction n generalizing r trace with
  | zero =>
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp
  | succ n ih =>
    obtain ⟨x, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
    have hlen := (hp 0).replies_length h₀
    by_cases hx : accept x = true
    · simp only [hx, ite_true] at h₁
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp h₁
      obtain ⟨hc, hb, ha⟩ := ih _ (fun i => hp i.succ) ht
      simp only [List.length_append, List.length_cons, hlen, hc]
      constructor
      · ring
      · exact ⟨by omega, fun h => by have := ha h; omega⟩
    · simp only [hx] at h₁
      obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp h₁
      simp [hlen]

/-- Literal interpreted branch equation; the rejected branch never reads the suffix. -/
theorem run_untilReject_succ (score : ℝ → E → E) (accept : X → Bool)
    (n : ℕ) (p : Fin (n + 1) → ScoreProgram ι X) :
    run score (untilReject accept (n + 1) p) =
      let head := run score (p 0)
      if accept head.1 then
        let tail := run score (untilReject accept n (fun i => p i.succ))
        ((tail.1.1, head.1 :: tail.1.2), head.2 ++ tail.2)
      else ((false, [head.1]), head.2) := by
  simp only [untilReject, run_bind]
  split <;> simp only [run_map, run, List.append_nil]

/-- A rejection includes its rejecting test; the empty sequence is successful. -/
theorem untilReject_replies_nonempty (accept : X → Bool) (n : ℕ)
    (p : Fin n → ScoreProgram ι X) {r : Bool × List X} {trace : List (ScoreEvent ι)}
    (hr : Replies (untilReject accept n p) r trace) (hf : r.1 = false) :
    0 < r.2.length := by
  cases n with
  | zero =>
    obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp hr
    simp at hf
  | succ n =>
    obtain ⟨x, t₀, t₁, _, h₁, _⟩ := (replies_bind_iff _ _ _ _).mp hr
    by_cases hx : accept x = true
    · simp only [hx, ite_true] at h₁
      obtain ⟨tail, _, rfl⟩ := (replies_map_iff _ _ _ _).mp h₁
      simp
    · simp only [hx] at h₁
      obtain ⟨rfl, _⟩ := (replies_done_iff _ _ _).mp h₁
      simp

/-- Pure finite denotation: neither future programs nor skipped random coordinates are read. -/
def untilRejectValues (accept : X → Bool) : (n : ℕ) → (Fin n → X) → Bool × List X
  | 0, _ => (true, [])
  | n + 1, x => if accept (x 0) then
      let tail := untilRejectValues accept n (fun i => x i.succ)
      (tail.1, x 0 :: tail.2)
    else (false, [x 0])

theorem run_untilReject_result (score : ℝ → E → E) (accept : X → Bool)
    (n : ℕ) (p : Fin n → ScoreProgram ι X) :
    (run score (untilReject accept n p)).1 =
      untilRejectValues accept n (fun i => (run score (p i)).1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_untilReject_succ]
    dsimp only
    split <;> simp_all [untilRejectValues]

theorem untilRejectValues_take (accept : X → Bool) (n : ℕ) (x : Fin n → X) :
    (untilRejectValues accept n x).2 =
      (List.ofFn x).take (untilRejectValues accept n x).2.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [untilRejectValues, List.ofFn_succ]
    split
    · simp only [List.length_cons, List.take_succ_cons]
      exact congrArg (List.cons (x 0)) (ih _)
    · simp

/-- The actual records form exactly a prefix, retaining the failed test and no skipped suffix. -/
theorem run_untilReject_used_prefix (score : ℝ → E → E) (accept : X → Bool)
    (n : ℕ) (p : Fin n → ScoreProgram ι X) :
    (run score (untilReject accept n p)).1.2 =
      (List.ofFn fun i => (run score (p i)).1).take
        (run score (untilReject accept n p)).1.2.length := by
  rw [run_untilReject_result]
  exact untilRejectValues_take _ _ _

end SqrtDiffusion.Algorithm.Execution.ScoreProgram
