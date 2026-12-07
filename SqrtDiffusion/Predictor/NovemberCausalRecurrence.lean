import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# November causal predictor: the nodal recurrence and its chronology

This file isolates the nodal part of the Euler-plus-displacement algorithm in
the November manuscript's eqs. euler-trajectory, causal-stencil, and causal-update.
The stencil, weight antiderivatives and mesh are explicit inputs. The API does
not yet prove that the manuscript's concrete mesh supplies those inputs, nor
does it assert any posterior, probabilistic, or differentiability result.
-/

open scoped BigOperators
noncomputable section

namespace SqrtDiffusion.Predictor.NovemberCausal

universe v

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transition data needed for nodal positions. `primitive j` is the
integral of the j-th cardinal polynomial from zero to one. A separate analytic
adapter is responsible for the realization of these scalars. -/
structure NodalMesh (r : ℕ) where
  time : ℕ → ℝ
  startup : ℕ
  stencil : ℕ → Fin (r + 1) → ℕ
  prior : ∀ i j, stencil i j ≤ i
  primitive : Fin (r + 1) → ℝ

def euler (z cache : E) (t : ℝ) : E :=
  z + (Real.exp t - 1) • cache

/-- The residual (f_i) at an already queried physical point; the left endpoint
is zero and is never passed to the nodal oracle. -/
def datum {r : ℕ} (m : NodalMesh r) (cache : E)
    (oracle : ℕ → E → E) (history : ℕ → E) (k : ℕ) : E :=
  if k = 0 then 0 else oracle k (history k) - Real.exp (m.time k) • cache

/-- The explicit left-to-right recursion. The state is a total function, with
only indices up to the current cell being live. `Function.update` sets exactly
one new position. The oracle signature isolates a fixed realization of the
independent per-node tapes; this is not yet a theorem about their law. -/
def history {r : ℕ} (m : NodalMesh r) (z cache : E)
    (oracle : ℕ → E → E) : ℕ → ℕ → E
  | 0 => fun _ => z
  | i + 1 =>
    let prev := history m z cache oracle i
    let e := euler z cache (m.time (i + 1))
    let next := if i < m.startup then e else
      e + (prev i - euler z cache (m.time i)) +
        (m.time (i + 1) - m.time i) •
          (∑ j, m.primitive j • datum m cache oracle prev (m.stencil i j))
    Function.update prev (i + 1) next

/-- Positions that are already live survive the next update. -/
theorem history_step_eq_of_le {r : ℕ} (m : NodalMesh r) (z cache : E)
    (oracle : ℕ → E → E) {k i : ℕ} (hk : k ≤ i) :
    history m z cache oracle (i + 1) k = history m z cache oracle i k := by
  have hne : k ≠ i + 1 := by omega
  simp [history, Function.update_of_ne hne]

/-- The physical position presented to the query at node `i`. -/
def position {r : ℕ} (m : NodalMesh r) (z cache : E)
    (oracle : ℕ → E → E) (i : ℕ) : E :=
  history m z cache oracle i i

theorem history_eq_position {r : ℕ} (m : NodalMesh r) (z cache : E)
    (oracle : ℕ → E → E) {k i : ℕ} (hk : k ≤ i) :
    history m z cache oracle i k = position m z cache oracle k := by
  induction i with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ i ih =>
    by_cases h : k ≤ i
    · exact (history_step_eq_of_le m z cache oracle h).trans (ih h)
    · have : k = i + 1 := by omega
      subst k
      rfl

/-- Agreement of nodal answers below a given time entails agreement of its
query point. In particular, the current Gaussian seed/answer can be changed
arbitrarily without moving the point where it is evaluated. -/
theorem history_prefix_congr {r : ℕ} (m : NodalMesh r) (z cache : E)
    {oracle oracle' : ℕ → E → E} (i : ℕ)
    (hagree : ∀ k < i, ∀ x, oracle k x = oracle' k x) :
    history m z cache oracle i = history m z cache oracle' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp := ih (fun k hk => hagree k (by omega))
    have hd : ∀ k ≤ i, datum m cache oracle (history m z cache oracle i) k =
        datum m cache oracle' (history m z cache oracle' i) k := by
      intro k hk
      rw [hp]
      simp only [datum]
      split
      · rfl
      · rw [hagree k (by omega)]
    have hsum :
        (∑ j, m.primitive j • datum m cache oracle (history m z cache oracle i) (m.stencil i j)) =
        ∑ j, m.primitive j • datum m cache oracle' (history m z cache oracle' i) (m.stencil i j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hd _ (m.prior i j)]
    simp only [history]
    congr 1
    split
    · rfl
    · rw [← hp] at hsum
      rw [hsum, ← hp]

theorem position_prefix_congr {r : ℕ} (m : NodalMesh r) (z cache : E)
    {oracle oracle' : ℕ → E → E} (i : ℕ)
    (hagree : ∀ k < i, ∀ x, oracle k x = oracle' k x) :
    position m z cache oracle i = position m z cache oracle' i :=
  congrFun (history_prefix_congr m z cache i hagree) i

@[simp] theorem position_zero {r : ℕ} (m : NodalMesh r) (z cache : E)
    (oracle : ℕ → E → E) : position m z cache oracle 0 = z := rfl

/-- Euler startup no longer needs any analytic regularity assumption. -/
theorem position_eq_euler_of_pos_le_startup {r : ℕ} (m : NodalMesh r) (z cache : E)
    (oracle : ℕ → E → E) {i : ℕ} (hi : 0 < i) (hs : i ≤ m.startup) :
    position m z cache oracle i = euler z cache (m.time i) := by
  cases i with
  | zero => omega
  | succ i =>
    have h : i < m.startup := by omega
    simp [position, history, h]

/-- A single transition with a paid oracle. The supplied action returns the
nodal mean estimate, which is stored as a residual. At node zero the same
branch instead stores zero without calling the oracle. -/
def paidDatum {M : Type → Type v} [Pure M] [Functor M]
    {r : ℕ} (m : NodalMesh r) (cache : E) (oracle : ℕ → E → M E)
    (point : E) (i : ℕ) : M E :=
  if i = 0 then pure 0
  else (fun y => y - Real.exp (m.time i) • cache) <$> oracle i point

/-- The exact finite paid execution: the residual at node `i` is obtained
once and every later reference is a read from the stored table. The terminal
node is returned without invoking its oracle. -/
def paidRun {M : Type → Type v} [Monad M]
    {r : ℕ} (m : NodalMesh r) (z cache : E) (oracle : ℕ → E → M E) :
    ℕ → M (E × (ℕ → E))
  | 0 => pure (z, fun _ => 0)
  | i + 1 => do
    let (point, table) ← paidRun m z cache oracle i
    let value ← paidDatum m cache oracle point i
    let nextTable := Function.update table i value
    let e := euler z cache (m.time (i + 1))
    let nextPoint := if i < m.startup then e else
      e + (point - euler z cache (m.time i)) +
        (m.time (i + 1) - m.time i) •
          (∑ j, m.primitive j • nextTable (m.stencil i j))
    pure (nextPoint, nextTable)

/-- Writer interpretation: record each actual paid action in execution order. -/
def tracedOracle (oracle : ℕ → E → E) (i : ℕ) (x : E) : StateM (List ℕ) E :=
  fun seen => (oracle i x, seen ++ [i])

/-- Specification of the observed query indices, independently of oracle answers. -/
def paidIndices : ℕ → List ℕ
  | 0 => []
  | i + 1 => paidIndices i ++ if i = 0 then [] else [i]

theorem paidRun_trace {r : ℕ} (m : NodalMesh r) (z cache : E)
    (oracle : ℕ → E → E) (N : ℕ) (seen : List ℕ) :
    ((paidRun m z cache (tracedOracle oracle) N).run seen).2 = seen ++ paidIndices N := by
  induction N with
  | zero =>
    change seen = seen ++ []
    simp
  | succ i ih =>
    simp only [paidRun, StateT.run_bind]
    generalize hres : (paidRun m z cache (tracedOracle oracle) i).run seen = result
    rcases result with ⟨⟨point, table⟩, trace⟩
    have ht : trace = seen ++ paidIndices i := by simpa only [hres] using ih
    simp only [paidDatum, paidIndices]
    by_cases hi : i = 0
    · simp only [hi, ite_true, List.append_nil]
      change trace = seen ++ paidIndices 0
      simpa only [hi] using ht
    · simp only [hi, ite_false]
      change trace ++ [i] = seen ++ (paidIndices i ++ [i])
      rw [ht, List.append_assoc]

theorem paidDatum_traced_value {r : ℕ} (m : NodalMesh r) (cache : E)
    (oracle : ℕ → E → E) (point : E) (i : ℕ) (seen : List ℕ) :
    ((paidDatum m cache (tracedOracle oracle) point i).run seen).1 =
      datum m cache oracle (fun _ => point) i := by
  simp only [paidDatum, datum]
  split <;> rfl

/-- The paid run returns the pure nodal position, and its live residuals
equal exactly the data at the already presented physical query points. -/
theorem paidRun_represents_history {r : ℕ} (m : NodalMesh r) (z cache : E)
    (oracle : ℕ → E → E) (N : ℕ) (seen : List ℕ) :
    let res := ((paidRun m z cache (tracedOracle oracle) N).run seen).1
    res.1 = position m z cache oracle N ∧
      ∀ k < N, res.2 k = datum m cache oracle (history m z cache oracle N) k := by
  induction N with
  | zero =>
    exact ⟨rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ i ih =>
    simp only [paidRun, StateT.run_bind]
    generalize hres : (paidRun m z cache (tracedOracle oracle) i).run seen = result
    rcases result with ⟨⟨point, table⟩, trace⟩
    have hbase : point = position m z cache oracle i ∧
        ∀ k < i, table k = datum m cache oracle (history m z cache oracle i) k := by
      simpa only [hres] using ih
    rcases hbase with ⟨hp, htable⟩
    change
      (let val := ((paidDatum m cache (tracedOracle oracle) point i).run trace).1
       let tbl := Function.update table i val
       let x := if i < m.startup then euler z cache (m.time (i + 1)) else
         euler z cache (m.time (i + 1)) + (point - euler z cache (m.time i)) +
           (m.time (i + 1) - m.time i) •
             (∑ j, m.primitive j • tbl (m.stencil i j))
       x = position m z cache oracle (i + 1) ∧
         ∀ k < i + 1, tbl k = datum m cache oracle (history m z cache oracle (i + 1)) k)
    generalize hd : (paidDatum m cache (tracedOracle oracle) point i).run trace = paid
    rcases paid with ⟨value, paidTrace⟩
    have hvalue : value = datum m cache oracle (history m z cache oracle i) i := by
      have hv := paidDatum_traced_value m cache oracle point i trace
      rw [hd] at hv
      simpa [datum, hp, position] using hv
    have hnew : ∀ k ≤ i, Function.update table i value k =
        datum m cache oracle (history m z cache oracle i) k := by
      intro k hk
      by_cases he : k = i
      · subst k
        simpa using hvalue
      · rw [Function.update_of_ne he]
        exact htable k (by omega)
    constructor
    · change (if i < m.startup then euler z cache (m.time (i + 1)) else
        euler z cache (m.time (i + 1)) + (point - euler z cache (m.time i)) +
          (m.time (i + 1) - m.time i) •
            (∑ j, m.primitive j • Function.update table i value (m.stencil i j))) =
          position m z cache oracle (i + 1)
      have hsum : (∑ j, m.primitive j • Function.update table i value (m.stencil i j)) =
          ∑ j, m.primitive j • datum m cache oracle (history m z cache oracle i) (m.stencil i j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hnew _ (m.prior i j)]
      rw [hsum, hp]
      simp [position, history]
    · intro k hk
      change Function.update table i value k =
        datum m cache oracle (history m z cache oracle (i + 1)) k
      have hk' : k ≤ i := by omega
      rw [hnew _ hk']
      simp only [datum, history_step_eq_of_le m z cache oracle hk']

theorem paidIndices_succ (i : ℕ) : paidIndices (i + 1) = List.range' 1 i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [paidIndices, ih, ite_eq_right (by omega)]
    rw [List.range'_concat]
    simp [Nat.add_comm]

theorem paidIndices_length (N : ℕ) : (paidIndices N).length = N - 1 := by
  cases N with
  | zero => rfl
  | succ i => rw [paidIndices_succ, List.length_range']; omega

end SqrtDiffusion.Predictor.NovemberCausal
