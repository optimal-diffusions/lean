import SqrtDiffusion.Algorithm.Execution.ScoreProgram

/-! # Query transitions and prefixes

Arbitrary raw replies have a uniform syntactic count. Agreement with a fixed
physical score is a separate hypothesis for deterministic prefix consistency.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.ScoreProgram
universe u v
variable {ι : Type u} {X : Type v}
local notation "E" => EuclideanSpace ℝ ι

/-- An actual prefix of call instructions, with its residual program. -/
inductive Prefix : ScoreProgram ι X → List (ScoreEvent ι) → ScoreProgram ι X → Prop where
  | nil (p) : Prefix p [] p
  | call (q : Oracle.ScoreEvaluation (ι := ι)) (next : E → ScoreProgram ι X)
      (raw : E) {trace tail} (rest : Prefix (next raw) trace tail) :
      Prefix (.call q next) ((q, raw) :: trace) tail

theorem ExactCalls.prefix_remaining {n : ℕ} {p tail : ScoreProgram ι X}
    (h : ExactCalls n p) {trace : List (ScoreEvent ι)} (r : Prefix p trace tail) :
    ∃ m, n = trace.length + m ∧ ExactCalls m tail := by
  induction r generalizing n with
  | nil p => exact ⟨n, by simp, h⟩
  | call q next raw rest ih =>
    cases h with
    | call _ _ hn =>
      obtain ⟨m, hm, he⟩ := ih (hn raw)
      exact ⟨m, by simp; omega, he⟩

theorem ExactCalls.prefix_length_le {n : ℕ} {p tail : ScoreProgram ι X}
    (h : ExactCalls n p) {trace : List (ScoreEvent ι)} (r : Prefix p trace tail) :
    trace.length ≤ n := by
  obtain ⟨m, hm, _⟩ := h.prefix_remaining r
  omega

/-- After the prescribed number of calls every possible raw-reply path is done. -/
theorem ExactCalls.prefix_done {n : ℕ} {p tail : ScoreProgram ι X}
    (h : ExactCalls n p) {trace : List (ScoreEvent ι)} (r : Prefix p trace tail)
    (hlen : trace.length = n) : ∃ x, tail = .done x := by
  obtain ⟨m, hm, he⟩ := h.prefix_remaining r
  have : m = 0 := by omega
  subst m
  cases he with | done x => exact ⟨x, rfl⟩

theorem Replies.prefix {p : ScoreProgram ι X} {x : X} {trace : List (ScoreEvent ι)}
    (h : Replies p x trace) : Prefix p trace (.done x) := by
  induction h with
  | done x => exact .nil _
  | call q next raw rest ih => exact .call q next raw ih

theorem Prefix.run_append (score : ℝ → E → E) {p tail : ScoreProgram ι X}
    {trace : List (ScoreEvent ι)} (h : Prefix p trace tail)
    (ha : ∀ e ∈ trace, e.2 = score e.1.variance e.1.physicalPoint) :
    run score p = ((run score tail).1, trace ++ (run score tail).2) := by
  induction h with
  | nil p => simp
  | call q next raw rest ih =>
    have hr : raw = score q.variance q.physicalPoint := ha (q, raw) (by simp)
    have ht := ih (fun e he => ha e (by simp [he]))
    subst raw
    simp [run, ht]

theorem Prefix.trace_isPrefix (score : ℝ → E → E) {p tail : ScoreProgram ι X}
    {trace : List (ScoreEvent ι)} (h : Prefix p trace tail)
    (ha : ∀ e ∈ trace, e.2 = score e.1.variance e.1.physicalPoint) :
    trace.IsPrefix (run score p).2 := by
  rw [h.run_append score ha]
  exact List.prefix_append _ _

end SqrtDiffusion.Algorithm.Execution.ScoreProgram
