import SqrtDiffusion.Oracle.Queries

/-! # Literal physical score instructions

The program is constructed before its oracle is supplied. Each `call` consumes
one raw physical score vector. The interpreter alone calls the score and appends
its event. Normalization and sequencing are pure. This is exact-real oracle
semantics, not a bit-complexity or compiled-code runtime model.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution

universe u v w
variable {ι : Type u}
local notation "E" => EuclideanSpace ℝ ι

abbrev ScoreEvent (ι : Type u) := Oracle.ScoreEvaluation (ι := ι) × EuclideanSpace ℝ ι

/-- No oracle, cost, completed trace or correctness certificate is a field. -/
inductive ScoreProgram (ι : Type u) (X : Type v) : Type (max u v) where
  | done (value : X)
  | call (query : Oracle.ScoreEvaluation (ι := ι))
      (next : EuclideanSpace ℝ ι → ScoreProgram ι X)

namespace ScoreProgram
variable {X : Type v} {Y : Type w}

/-- Exactly one physical score evaluation occurs in this clause. -/
def run (score : ℝ → E → E) : ScoreProgram ι X → X × List (ScoreEvent ι)
  | .done x => (x, [])
  | .call q next =>
    let raw := score q.variance q.physicalPoint
    let rest := run score (next raw)
    (rest.1, (q, raw) :: rest.2)

/-- Structural sequencing; it never evaluates the score. -/
def bind (p : ScoreProgram ι X) (next : X → ScoreProgram ι Y) : ScoreProgram ι Y :=
  match p with
  | .done x => next x
  | .call q rest => .call q (fun raw => bind (rest raw) next)

def map (f : X → Y) (p : ScoreProgram ι X) : ScoreProgram ι Y :=
  p.bind (fun x => .done (f x))

theorem run_bind (score : ℝ → E → E) (p : ScoreProgram ι X)
    (next : X → ScoreProgram ι Y) :
    run score (p.bind next) =
      let a := run score p
      let b := run score (next a.1)
      (b.1, a.2 ++ b.2) := by
  induction p with
  | done x => simp [bind, run]
  | call q rest ih => simp [bind, run, ih]

theorem run_map (score : ℝ → E → E) (f : X → Y) (p : ScoreProgram ι X) :
    run score (p.map f) = (f (run score p).1, (run score p).2) := by
  simp [map, run_bind, run]

/-- Exact query depth on every raw-reply path, not just one chosen oracle. -/
inductive ExactCalls : ℕ → ScoreProgram ι X → Prop where
  | done (x : X) : ExactCalls 0 (.done x)
  | call {n : ℕ} (q : Oracle.ScoreEvaluation (ι := ι))
      (next : E → ScoreProgram ι X) (h : ∀ raw, ExactCalls n (next raw)) :
      ExactCalls (n + 1) (.call q next)

theorem ExactCalls.run_length {n : ℕ} {p : ScoreProgram ι X} (h : ExactCalls n p)
    (score : ℝ → E → E) : (run score p).2.length = n := by
  induction h with
  | done => rfl
  | call q next h ih => simp [run, ih]

theorem ExactCalls.bind {n m : ℕ} {p : ScoreProgram ι X} (h : ExactCalls n p)
    (next : X → ScoreProgram ι Y) (hn : ∀ x, ExactCalls m (next x)) :
    ExactCalls (n + m) (p.bind next) := by
  induction h with
  | done x => simpa [ScoreProgram.bind] using hn x
  | @call n q rest h ih =>
    simpa [ScoreProgram.bind, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ExactCalls.call q (fun raw => (rest raw).bind next) ih

theorem ExactCalls.map {n : ℕ} {p : ScoreProgram ι X} (h : ExactCalls n p) (f : X → Y) :
    ExactCalls n (p.map f) := by
  simpa [ScoreProgram.map] using h.bind (fun x => .done (f x)) (fun x => ExactCalls.done (f x))

/-- Raw physical score instruction, with no normalization yet. -/
def ask (q : Oracle.ScoreEvaluation (ι := ι)) : ScoreProgram ι E := .call q .done

/-- The project's original normalized value is obtained with one physical call. -/
def normalizedAsk (q : Oracle.ScoreEvaluation (ι := ι)) : ScoreProgram ι E :=
  (ask q).map (fun raw => q.point + Oracle.noiseScale q.time • raw)

theorem run_normalizedAsk (score : ℝ → E → E) (q : Oracle.ScoreEvaluation (ι := ι)) :
    run score (normalizedAsk q) =
      (q.evaluate score, [(q, score q.variance q.physicalPoint)]) := rfl

theorem normalizedAsk_exactCalls (q : Oracle.ScoreEvaluation (ι := ι)) :
    ExactCalls 1 (normalizedAsk q) :=
  (ExactCalls.call q _ (fun raw => ExactCalls.done raw)).map _

/-- A finite selected raw-response execution, independent of any score function. -/
inductive Replies : ScoreProgram ι X → X → List (ScoreEvent ι) → Prop where
  | done (x : X) : Replies (.done x) x []
  | call (q : Oracle.ScoreEvaluation (ι := ι)) (next : E → ScoreProgram ι X)
      (raw : E) {x : X} {trace : List (ScoreEvent ι)}
      (rest : Replies (next raw) x trace) : Replies (.call q next) x ((q, raw) :: trace)

theorem run_replies (score : ℝ → E → E) (p : ScoreProgram ι X) :
    Replies p (run score p).1 (run score p).2 := by
  induction p with
  | done x => exact .done x
  | call q next ih => exact .call q next _ (ih _)

theorem ExactCalls.replies_length {n : ℕ} {p : ScoreProgram ι X} (h : ExactCalls n p)
    {x : X} {trace : List (ScoreEvent ι)} (r : Replies p x trace) : trace.length = n := by
  induction r generalizing n with
  | done x => cases h; rfl
  | call q next raw rest ih => cases h with | call _ _ hn => simpa using ih (hn raw)

/-- Every event in the deterministic run contains its actual physical answer. -/
theorem run_answers (score : ℝ → E → E) (p : ScoreProgram ι X) :
    ∀ e ∈ (run score p).2, e.2 = score e.1.variance e.1.physicalPoint := by
  induction p with
  | done x => simp [run]
  | call q next ih =>
    intro e he
    simp only [run, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact ih _ e he

end ScoreProgram
end SqrtDiffusion.Algorithm.Execution
