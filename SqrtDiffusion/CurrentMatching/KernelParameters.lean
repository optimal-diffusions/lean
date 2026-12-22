import SqrtDiffusion.CurrentMatching.KernelCompiler

/-! Exogenous public data remain an explicit part of the algorithm seed.
The pointwise identities compare to the fixed-label compiler on every tape,
including nontermination, without storing an offline tape in fresh data. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

def parameterizedAlgorithm (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) : DiffusionLower.Algorithm (L × Tape) Q R O where
  query := fun n p replies => (nextAction F n p.1 p.2 replies).elim (fun _ => q₀) id
  stop := fun n p replies => (nextAction F n p.1 p.2 replies).elim (fun _ => true) (fun _ => false)
  out := fun n p replies => (nextAction F n p.1 p.2 replies).elim id (fun _ => o₀)
  measurable_query := fun n => (measurable_const.sumElim measurable_id).comp (measurable_nextAction F hF n)
  measurable_stop := fun n => (measurable_const.sumElim measurable_const).comp (measurable_nextAction F hF n)
  measurable_out := fun n => (measurable_id.sumElim measurable_const).comp (measurable_nextAction F hF n)

theorem parameterized_transcript (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (w : Tape) (f : Q → R) (n : ℕ) :
    (parameterizedAlgorithm F hF q₀ o₀).transcript f (l,w) n = (algorithm F hF q₀ o₀ l).transcript f w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DiffusionLower.Algorithm.transcript_succ,DiffusionLower.Algorithm.transcript_succ,ih]
    rfl

theorem parameterized_stopped (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (w : Tape) (f : Q → R) (n : ℕ) :
    (parameterizedAlgorithm F hF q₀ o₀).stopped f (l,w) n = (algorithm F hF q₀ o₀ l).stopped f w n := by
  unfold DiffusionLower.Algorithm.stopped
  rw [parameterized_transcript]
  rfl

theorem parameterized_halts (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (w : Tape) (f : Q → R) :
    (parameterizedAlgorithm F hF q₀ o₀).Halts f (l,w) ↔ (algorithm F hF q₀ o₀ l).Halts f w := by
  simp only [DiffusionLower.Algorithm.Halts,parameterized_stopped]

theorem parameterized_count (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (w : Tape) (f : Q → R) :
    (parameterizedAlgorithm F hF q₀ o₀).queryCount f (l,w) = (algorithm F hF q₀ o₀ l).queryCount f w := by
  simp only [DiffusionLower.Algorithm.queryCount,DiffusionLower.Algorithm.Active,parameterized_stopped]
  apply tsum_congr
  intro n
  exact congrArg (fun dc : Decidable (∀ j ≤ n, (algorithm F hF q₀ o₀ l).stopped f w j = false) =>
    @ite ENNReal _ dc 1 0) (Subsingleton.elim _ _)

theorem parameterized_result (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (w : Tape) (f : Q → R) :
    (parameterizedAlgorithm F hF q₀ o₀).result f (l,w) = (algorithm F hF q₀ o₀ l).result f w := by
  have ht : (parameterizedAlgorithm F hF q₀ o₀).haltTime f (l,w) =
      (algorithm F hF q₀ o₀ l).haltTime f w := by
    classical
    by_cases h : (algorithm F hF q₀ o₀ l).Halts f w
    · have hp := (parameterized_halts F hF q₀ o₀ l w f).mpr h
      rw [DiffusionLower.Algorithm.haltTime,dite_eq_left hp,DiffusionLower.Algorithm.haltTime,dite_eq_left h]
      exact Nat.find_congr' (by intro n; rw [parameterized_stopped])
    · have hp : ¬ (parameterizedAlgorithm F hF q₀ o₀).Halts f (l,w) :=
        fun hh => h ((parameterized_halts F hF q₀ o₀ l w f).mp hh)
      simp only [DiffusionLower.Algorithm.haltTime,dite_eq_right hp,dite_eq_right h]
  unfold DiffusionLower.Algorithm.result
  rw [ht,parameterized_transcript]
  rfl

end SqrtDiffusion.CurrentMatching.KernelCompiler
