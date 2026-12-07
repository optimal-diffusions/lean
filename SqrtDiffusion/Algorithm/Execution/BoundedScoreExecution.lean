import SqrtDiffusion.Algorithm.Execution.ScoreExecution
import SqrtDiffusion.Algorithm.Execution.ScoreSequence

/-! # Bounded physical instructions with genuine early return -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.ScoreProgram
universe u v w
variable {ι : Type u} {X : Type v} {Y : Type w}

/-- A return may leave allowance unused; every raw continuation has smaller depth. -/
inductive CallsAtMost : ℕ → ScoreProgram ι X → Prop where
  | done (n : ℕ) (x : X) : CallsAtMost n (.done x)
  | call {n : ℕ} (q : Oracle.ScoreEvaluation (ι := ι))
      (next : EuclideanSpace ℝ ι → ScoreProgram ι X)
      (h : ∀ raw, CallsAtMost n (next raw)) : CallsAtMost (n + 1) (.call q next)

theorem ExactCalls.atMost {n : ℕ} {p : ScoreProgram ι X} (h : ExactCalls n p) :
    CallsAtMost n p := by
  induction h with
  | done x => exact .done 0 x
  | call q next _ ih => exact .call q next ih

theorem CallsAtMost.mono {n m : ℕ} {p : ScoreProgram ι X}
    (h : CallsAtMost n p) (hnm : n ≤ m) : CallsAtMost m p := by
  induction h generalizing m with
  | done n x => exact .done m x
  | @call n q next _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .call q next (fun raw => ih raw (by omega))

theorem CallsAtMost.bind {n m : ℕ} {p : ScoreProgram ι X}
    (h : CallsAtMost n p) (next : X → ScoreProgram ι Y)
    (hn : ∀ x, CallsAtMost m (next x)) : CallsAtMost (n + m) (p.bind next) := by
  induction h with
  | done n x => exact (hn x).mono (by omega)
  | @call n q rest _ ih =>
    simpa [ScoreProgram.bind, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      CallsAtMost.call q (fun raw => (rest raw).bind next) ih

theorem CallsAtMost.replies_length {n : ℕ} {p : ScoreProgram ι X}
    (h : CallsAtMost n p) {x : X} {trace : List (ScoreEvent ι)}
    (r : Replies p x trace) : trace.length ≤ n := by
  induction r generalizing n with
  | done => simp
  | call q next raw rest ih =>
    cases h with
    | call _ _ hn => simpa using Nat.succ_le_succ (ih (hn raw))

theorem CallsAtMost.run_length {n : ℕ} {p : ScoreProgram ι X}
    (h : CallsAtMost n p) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    (run score p).2.length ≤ n := h.replies_length (run_replies score p)

theorem CallsAtMost.prefix_remaining {n : ℕ} {p tail : ScoreProgram ι X}
    (h : CallsAtMost n p) {trace : List (ScoreEvent ι)} (r : Prefix p trace tail) :
    ∃ m, n = trace.length + m ∧ CallsAtMost m tail := by
  induction r generalizing n with
  | nil p => exact ⟨n, by simp, h⟩
  | call q next raw rest ih =>
    cases h with
    | call _ _ hn =>
      obtain ⟨m, hm, he⟩ := ih (hn raw)
      exact ⟨m, by simp; omega, he⟩

theorem CallsAtMost.prefix_length_le {n : ℕ} {p tail : ScoreProgram ι X}
    (h : CallsAtMost n p) {trace : List (ScoreEvent ι)} (r : Prefix p trace tail) :
    trace.length ≤ n := by
  obtain ⟨m, hm, _⟩ := h.prefix_remaining r
  omega

theorem CallsAtMost.prefix_done {n : ℕ} {p tail : ScoreProgram ι X}
    (h : CallsAtMost n p) {trace : List (ScoreEvent ι)} (r : Prefix p trace tail)
    (hlen : trace.length = n) : ∃ x, tail = .done x := by
  obtain ⟨m, hm, he⟩ := h.prefix_remaining r
  have : m = 0 := by omega
  subst m
  cases he with | done _ x => exact ⟨x, rfl⟩

/-- Structural decomposition retains the actual selected raw answers on each side. -/
theorem replies_bind_iff (p : ScoreProgram ι X) (next : X → ScoreProgram ι Y)
    (y : Y) (trace : List (ScoreEvent ι)) :
    Replies (p.bind next) y trace ↔
      ∃ x t₀ t₁, Replies p x t₀ ∧ Replies (next x) y t₁ ∧ trace = t₀ ++ t₁ := by
  induction p generalizing trace with
  | done x =>
    constructor
    · intro h; exact ⟨x, [], trace, .done x, h, rfl⟩
    · rintro ⟨x', t₀, t₁, h₀, h₁, he⟩
      cases h₀
      simpa [he, bind] using h₁
  | call q rest ih =>
    constructor
    · intro h
      cases h with
      | call _ _ raw hr =>
        obtain ⟨x, t₀, t₁, h₀, h₁, he⟩ := (ih raw _).mp hr
        exact ⟨x, (q, raw) :: t₀, t₁, .call q rest raw h₀, h₁, by simp [he]⟩
    · rintro ⟨x, t₀, t₁, h₀, h₁, he⟩
      cases h₀ with
      | call _ _ raw hr =>
        rw [he, List.cons_append]
        exact .call q _ raw ((ih raw _).mpr ⟨_, _, t₁, hr, h₁, rfl⟩)

theorem replies_done_iff (x y : X) (trace : List (ScoreEvent ι)) :
    Replies (.done x) y trace ↔ y = x ∧ trace = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .done _

theorem replies_map_iff (p : ScoreProgram ι X) (f : X → Y)
    (y : Y) (trace : List (ScoreEvent ι)) :
    Replies (p.map f) y trace ↔ ∃ x, Replies p x trace ∧ y = f x := by
  rw [ScoreProgram.map, replies_bind_iff]
  constructor
  · rintro ⟨x, t₀, t₁, h₀, h₁, he⟩
    obtain ⟨hy, ht⟩ := (replies_done_iff _ _ _).mp h₁
    subst t₁
    simp only [List.append_nil] at he
    subst trace
    exact ⟨x, h₀, hy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, trace, [], hx, .done _, by simp⟩

end SqrtDiffusion.Algorithm.Execution.ScoreProgram
