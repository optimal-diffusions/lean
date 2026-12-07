import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Adaptive randomized algorithms querying an oracle

Source: `main_lower.tex`, Section 2.1 (oracle model) and `eq:risk`.

An algorithm holds a private seed drawn before the run.  Given the seed and the
responses received so far it decides whether to stop, which query to ask next,
and, on stopping, what to output.  Nothing restricts the query points, the
noise variances, or the stopping rule; computation between evaluations is
unrestricted because the maps below are arbitrary measurable functions.

Queries, responses and outputs are kept abstract here.  Section 2.1 instantiates
them as `Qy = ℝ × ℝ^d` (a noise variance and a query point), `R = ℝ^d` (the full
score vector), and `O = ℝ^d`.

`queryCount` counts the score evaluations actually made: query `i` is made
exactly when the run is still `Active` after `i` responses.  It is `⊤` on runs
that never stop, so `∫⁻ queryCount` is the uniform expected count of `eq:risk`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace DiffusionLower

universe uΩ uQ uR uO

variable {Ω : Type uΩ} {Qy : Type uQ} {R : Type uR} {O : Type uO}
  [MeasurableSpace Ω] [MeasurableSpace Qy] [MeasurableSpace R] [MeasurableSpace O]

/-- An adaptive randomized algorithm with a private seed in `Ω`, asking queries
in `Qy`, receiving responses in `R`, and returning an output in `O`. -/
structure Algorithm (Ω : Type uΩ) (Qy : Type uQ) (R : Type uR) (O : Type uO)
    [MeasurableSpace Ω] [MeasurableSpace Qy] [MeasurableSpace R]
    [MeasurableSpace O] where
  /-- The query asked after `n` responses. -/
  query : (n : ℕ) → Ω → (Fin n → R) → Qy
  /-- Whether to stop after `n` responses. -/
  stop : (n : ℕ) → Ω → (Fin n → R) → Bool
  /-- The output returned on stopping after `n` responses. -/
  out : (n : ℕ) → Ω → (Fin n → R) → O
  measurable_query : ∀ n, Measurable fun p : Ω × (Fin n → R) => query n p.1 p.2
  measurable_stop : ∀ n, Measurable fun p : Ω × (Fin n → R) => stop n p.1 p.2
  measurable_out : ∀ n, Measurable fun p : Ω × (Fin n → R) => out n p.1 p.2

namespace Algorithm

variable (A : Algorithm Ω Qy R O)

/-- The first `n` responses of the run of `A` on the field `f` from seed `ω`. -/
def transcript (f : Qy → R) (ω : Ω) : (n : ℕ) → (Fin n → R) :=
  Nat.rec Fin.elim0 fun n prev => Fin.snoc prev (f (A.query n ω prev))

@[simp] theorem transcript_zero (f : Qy → R) (ω : Ω) :
    A.transcript f ω 0 = Fin.elim0 := rfl

theorem transcript_succ (f : Qy → R) (ω : Ω) (n : ℕ) :
    A.transcript f ω (n + 1)
      = Fin.snoc (A.transcript f ω n) (f (A.query n ω (A.transcript f ω n))) := rfl

/-- The `n`-th query of the run, made only when the run is still `Active`. -/
def nthQuery (f : Qy → R) (ω : Ω) (n : ℕ) : Qy := A.query n ω (A.transcript f ω n)

/-- The stop decision taken after `n` responses. -/
def stopped (f : Qy → R) (ω : Ω) (n : ℕ) : Bool := A.stop n ω (A.transcript f ω n)

/-- The run still asks its `n`-th query: no earlier decision stopped it. -/
def Active (f : Qy → R) (ω : Ω) (n : ℕ) : Prop :=
  ∀ j ≤ n, A.stopped f ω j = false

/-- The run stops at some point. -/
def Halts (f : Qy → R) (ω : Ω) : Prop := ∃ n, A.stopped f ω n = true

open Classical in
/-- The number of responses at which the run stops; junk off `Halts`. -/
noncomputable def haltTime (f : Qy → R) (ω : Ω) : ℕ :=
  if h : A.Halts f ω then Nat.find h else 0

open Classical in
/-- The output of the run; junk off `Halts`. -/
noncomputable def result (f : Qy → R) (ω : Ω) : O :=
  A.out (A.haltTime f ω) ω (A.transcript f ω (A.haltTime f ω))

open Classical in
/-- The number of score evaluations the run makes, `⊤` if it never stops. -/
noncomputable def queryCount (f : Qy → R) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, if A.Active f ω n then 1 else 0

/-! ### The run stops exactly after its active queries -/

theorem active_iff_lt_haltTime {f : Qy → R} {ω : Ω} (h : A.Halts f ω) (n : ℕ) :
    A.Active f ω n ↔ n < A.haltTime f ω := by
  have hfind : A.haltTime f ω = Nat.find h := by simp [haltTime, h]
  rw [hfind]
  constructor
  · intro hact
    by_contra hcon
    have hle : Nat.find h ≤ n := not_lt.mp hcon
    have := Nat.find_spec h
    have hfalse := hact _ hle
    rw [this] at hfalse
    exact Bool.noConfusion hfalse
  · intro hlt j hj
    have : ¬ (A.stopped f ω j = true) := Nat.find_min h (lt_of_le_of_lt hj hlt)
    simpa using this

theorem queryCount_eq_haltTime {f : Qy → R} {ω : Ω} (h : A.Halts f ω) :
    A.queryCount f ω = (A.haltTime f ω : ℝ≥0∞) := by
  classical
  have hfun : (fun n : ℕ => if A.Active f ω n then (1 : ℝ≥0∞) else 0)
      = fun n : ℕ => if n < A.haltTime f ω then (1 : ℝ≥0∞) else 0 := by
    funext n
    by_cases hn : A.Active f ω n
    · simp [hn, (A.active_iff_lt_haltTime h n).mp hn]
    · have hlt : ¬ n < A.haltTime f ω := fun hc => hn ((A.active_iff_lt_haltTime h n).mpr hc)
      simp [hn, hlt]
  have hzero : ∀ n ∉ Finset.range (A.haltTime f ω),
      (if n < A.haltTime f ω then (1 : ℝ≥0∞) else 0) = 0 := by
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [not_lt.mpr hn]
  have hone : ∀ n ∈ Finset.range (A.haltTime f ω),
      (if n < A.haltTime f ω then (1 : ℝ≥0∞) else 0) = 1 := by
    intro n hn
    simp [Finset.mem_range.mp hn]
  rw [queryCount, hfun, tsum_eq_sum hzero, Finset.sum_congr rfl hone, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]

theorem queryCount_eq_top_of_not_halts {f : Qy → R} {ω : Ω} (h : ¬ A.Halts f ω) :
    A.queryCount f ω = ⊤ := by
  classical
  have hact : ∀ n, A.Active f ω n := by
    intro n j _
    have : ¬ (A.stopped f ω j = true) := fun hc => h ⟨j, hc⟩
    simpa using this
  have : (fun n : ℕ => if A.Active f ω n then (1 : ℝ≥0∞) else 0) = fun _ => 1 := by
    funext n; simp [hact n]
  rw [queryCount, this]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-! ### Two fields agreeing on the queries of one run give the same run -/

theorem transcript_congr {f g : Qy → R} (ω : Ω) {N : ℕ}
    (h : ∀ i < N, f (A.nthQuery f ω i) = g (A.nthQuery f ω i)) :
    ∀ n ≤ N, A.transcript f ω n = A.transcript g ω n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hprev := ih (Nat.le_of_succ_le hn)
    rw [transcript_succ, transcript_succ, hprev]
    congr 1
    have := h n (Nat.lt_of_succ_le hn)
    rw [nthQuery, hprev] at this
    exact this

theorem stopped_congr {f g : Qy → R} (ω : Ω) {N : ℕ}
    (h : ∀ i < N, f (A.nthQuery f ω i) = g (A.nthQuery f ω i)) {n : ℕ} (hn : n ≤ N) :
    A.stopped f ω n = A.stopped g ω n := by
  rw [stopped, stopped, A.transcript_congr ω h n hn]

/-- The reference-coupling step of `lem:reference-mass`: if the two fields agree
on every query that the `f`-run actually makes, then the `g`-run stops at the
same time with the same output. -/
theorem result_congr {f g : Qy → R} {ω : Ω} (hf : A.Halts f ω)
    (h : ∀ i, A.Active f ω i → f (A.nthQuery f ω i) = g (A.nthQuery f ω i)) :
    A.Halts g ω ∧ A.haltTime g ω = A.haltTime f ω ∧ A.result g ω = A.result f ω := by
  set N := A.haltTime f ω with hN
  have hagree : ∀ i < N, f (A.nthQuery f ω i) = g (A.nthQuery f ω i) := fun i hi =>
    h i ((A.active_iff_lt_haltTime hf i).mpr hi)
  have hstopN : A.stopped f ω N = true := by
    have : N = Nat.find hf := by rw [hN]; simp [haltTime, hf]
    rw [this]; exact Nat.find_spec hf
  have hstopNg : A.stopped g ω N = true := by
    rw [← A.stopped_congr ω hagree (le_refl N)]; exact hstopN
  have hg : A.Halts g ω := ⟨N, hstopNg⟩
  have hmin : ∀ j < N, A.stopped g ω j = false := by
    intro j hj
    rw [← A.stopped_congr ω hagree (le_of_lt hj)]
    have : ¬ (A.stopped f ω j = true) := by
      have hNf : N = Nat.find hf := by rw [hN]; simp [haltTime, hf]
      rw [hNf] at hj; exact Nat.find_min hf hj
    simpa using this
  have hNg : A.haltTime g ω = N := by
    rw [show A.haltTime g ω = Nat.find hg by simp [haltTime, hg]]
    refine le_antisymm (Nat.find_le hstopNg) ?_
    by_contra hcon
    have hlt : Nat.find hg < N := not_le.mp hcon
    have := hmin _ hlt
    rw [Nat.find_spec hg] at this
    exact Bool.noConfusion this
  refine ⟨hg, hNg, ?_⟩
  rw [result, result, hNg, ← hN, A.transcript_congr ω hagree N (le_refl N)]

end Algorithm

end DiffusionLower
