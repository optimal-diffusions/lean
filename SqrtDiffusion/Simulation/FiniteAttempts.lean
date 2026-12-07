import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# A finite first-accept loop with an explicit fallback

An attempt's decision, proposal, and cost are functions of the same seed.
Only different attempts use independent seeds. The recursively defined seed
array is finite, and every branch terminates by recursion on its length.
This is the rejection-loop component of T7, not the bounded-drift theorem.
-/

open MeasureTheory

namespace SqrtDiffusion.Simulation

universe u v

/-- Exactly `R` seeds, without an infinite auxiliary random stream. -/
abbrev AttemptArray (Ω : Type u) : ℕ → Type u
  | 0 => PUnit
  | R + 1 => Ω × AttemptArray Ω R

instance {Ω : Type u} [MeasurableSpace Ω] (R : ℕ) :
    MeasurableSpace (AttemptArray Ω R) := by
  induction R with
  | zero => exact inferInstanceAs (MeasurableSpace PUnit)
  | succ R ih =>
    letI := ih
    exact inferInstanceAs (MeasurableSpace (Ω × AttemptArray Ω R))

variable {Ω : Type u} {E : Type v}

/-- Return the first accepted proposal, or the supplied fallback after exhaustion. -/
def runOutput (accept : Ω → Bool) (proposal : Ω → E) (fallback : E) :
    (R : ℕ) → AttemptArray Ω R → E
  | 0, _ => fallback
  | R + 1, a => if accept a.1 then proposal a.1 else runOutput accept proposal fallback R a.2

/-- The flag distinguishes fallback from an accepted proposal with the same value. -/
def runAccepted (accept : Ω → Bool) : (R : ℕ) → AttemptArray Ω R → Bool
  | 0, _ => false
  | R + 1, a => if accept a.1 then true else runAccepted accept R a.2

/-- Count every attempted seed, including the successful attempt. -/
def usedAttempts (accept : Ω → Bool) : (R : ℕ) → AttemptArray Ω R → ℕ
  | 0, _ => 0
  | R + 1, a => if accept a.1 then 1 else 1 + usedAttempts accept R a.2

/-- Count the cost of every executed attempt, including all rejected attempts. -/
def evaluationCount (accept : Ω → Bool) (cost : Ω → ℕ) :
    (R : ℕ) → AttemptArray Ω R → ℕ
  | 0, _ => 0
  | R + 1, a => cost a.1 + if accept a.1 then 0 else evaluationCount accept cost R a.2

/-- Every seed in the finite array rejects. -/
def allReject (accept : Ω → Bool) : (R : ℕ) → AttemptArray Ω R → Prop
  | 0, _ => True
  | R + 1, a => accept a.1 = false ∧ allReject accept R a.2

theorem usedAttempts_le (accept : Ω → Bool) (R : ℕ) (a : AttemptArray Ω R) :
    usedAttempts accept R a ≤ R := by
  induction R with
  | zero => simp [usedAttempts]
  | succ R ih =>
    simp only [usedAttempts]
    split_ifs
    · omega
    · have := ih a.2
      omega

theorem evaluationCount_le (accept : Ω → Bool) (cost : Ω → ℕ) (C : ℕ)
    (hcost : ∀ ω, cost ω ≤ C) (R : ℕ) (a : AttemptArray Ω R) :
    evaluationCount accept cost R a ≤ R * C := by
  induction R with
  | zero => simp [evaluationCount]
  | succ R ih =>
    simp only [evaluationCount]
    split_ifs
    · have := hcost a.1
      nlinarith
    · have := ih a.2
      have := hcost a.1
      nlinarith

theorem evaluationCount_const (accept : Ω → Bool) (C R : ℕ) (a : AttemptArray Ω R) :
    evaluationCount accept (fun _ => C) R a = usedAttempts accept R a * C := by
  induction R with
  | zero => simp [evaluationCount, usedAttempts]
  | succ R ih =>
    simp only [evaluationCount, usedAttempts]
    split_ifs <;> simp [ih, Nat.add_mul]

theorem runAccepted_eq_false_iff (accept : Ω → Bool) (R : ℕ) (a : AttemptArray Ω R) :
    runAccepted accept R a = false ↔ allReject accept R a := by
  induction R with
  | zero => simp [runAccepted, allReject]
  | succ R ih =>
    cases h : accept a.1 <;> simp [runAccepted, allReject, h, ih]

theorem runOutput_of_allReject (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (R : ℕ) (a : AttemptArray Ω R) (h : allReject accept R a) :
    runOutput accept proposal fallback R a = fallback := by
  induction R with
  | zero => rfl
  | succ R ih =>
    simp only [allReject] at h
    simpa [runOutput, h.1] using ih a.2 h.2

theorem usedAttempts_of_allReject (accept : Ω → Bool)
    (R : ℕ) (a : AttemptArray Ω R) (h : allReject accept R a) :
    usedAttempts accept R a = R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    simp only [allReject] at h
    simp [usedAttempts, h.1, ih a.2 h.2, Nat.add_comm]

variable [MeasurableSpace Ω] [MeasurableSpace E]

theorem measurable_runOutput (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (haccept : Measurable accept) (hproposal : Measurable proposal) (R : ℕ) :
    Measurable (runOutput accept proposal fallback R) := by
  induction R with
  | zero => exact measurable_const
  | succ R ih =>
    exact Measurable.ite ((haccept.comp measurable_fst) (measurableSet_singleton true))
      (hproposal.comp measurable_fst) (ih.comp measurable_snd)

theorem measurable_runAccepted (accept : Ω → Bool) (haccept : Measurable accept) (R : ℕ) :
    Measurable (runAccepted accept R) := by
  induction R with
  | zero => exact measurable_const
  | succ R ih =>
    exact Measurable.ite ((haccept.comp measurable_fst) (measurableSet_singleton true))
      measurable_const (ih.comp measurable_snd)

theorem measurable_usedAttempts (accept : Ω → Bool) (haccept : Measurable accept) (R : ℕ) :
    Measurable (usedAttempts accept R) := by
  induction R with
  | zero => exact measurable_const
  | succ R ih =>
    exact Measurable.ite ((haccept.comp measurable_fst) (measurableSet_singleton true))
      measurable_const (measurable_const.add (ih.comp measurable_snd))

theorem measurable_evaluationCount (accept : Ω → Bool) (cost : Ω → ℕ)
    (haccept : Measurable accept) (hcost : Measurable cost) (R : ℕ) :
    Measurable (evaluationCount accept cost R) := by
  induction R with
  | zero => exact measurable_const
  | succ R ih =>
    exact (hcost.comp measurable_fst).add <|
      Measurable.ite ((haccept.comp measurable_fst) (measurableSet_singleton true))
        measurable_const (ih.comp measurable_snd)

/-- The concrete law of the finite independent seed array. -/
noncomputable def attemptArrayLaw (μ : Measure Ω) : (R : ℕ) → Measure (AttemptArray Ω R)
  | 0 => Measure.dirac PUnit.unit
  | R + 1 => μ.prod (attemptArrayLaw μ R)

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℕ) :
    IsProbabilityMeasure (attemptArrayLaw μ R) := by
  induction R with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | succ R ih =>
    have := ih
    exact inferInstanceAs (IsProbabilityMeasure (μ.prod (attemptArrayLaw μ R)))

/-- The source order-`n` estimator calls the drift `n` times; sum its order costs. -/
def perAttemptEvaluations (m : ℕ) : ℕ := ∑ n ∈ Finset.range m, (n + 1)

theorem perAttemptEvaluations_eq (m : ℕ) : perAttemptEvaluations m = m * (m + 1) / 2 := by
  have h : perAttemptEvaluations m * 2 = m * (m + 1) := by
    induction m with
    | zero => simp [perAttemptEvaluations]
    | succ m ih =>
      simp only [perAttemptEvaluations, Finset.sum_range_succ] at *
      nlinarith
  omega

omit [MeasurableSpace Ω] in
/-- This is a pointwise loop bound. The estimator's actual call-count contract is separate. -/
theorem boundedDriftRejection_count (accept : Ω → Bool) (m R : ℕ)
    (a : AttemptArray Ω R) :
    evaluationCount accept (fun _ => perAttemptEvaluations m) R a ≤ R * (m * (m + 1) / 2) := by
  simpa [perAttemptEvaluations_eq] using
    evaluationCount_le accept (fun _ => perAttemptEvaluations m) (perAttemptEvaluations m)
      (fun _ => le_rfl) R a

end SqrtDiffusion.Simulation
