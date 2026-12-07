import SqrtDiffusion.Simulation.PhysicalTimeNestedRecord
import SqrtDiffusion.Algorithm.Execution.ScoreProgram

/-! Typed physical instructions, complete raw traces, and deterministic counts. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin (E Site StepSeed Record Seed valid acceptance)
open SqrtDiffusion.Algorithm.Execution ScoreProgram
attribute [local instance] Classical.propDecidable

/-- Literal damped-reference skeleton, querying the supplier after the inner record. -/
def skeletonOracle (d : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d) : ℝ → List (StepSeed d) → ScoreProgram (Fin d) (Record d)
  | t, [] => .done (gamma t + Real.sqrt (variance eta alpha t) • leaf, 1, [], 0, [])
  | t, q :: qs =>
    let u := t * (1 - (gaussianCoin q.1)^2)
    (skeletonOracle d drift eta alpha gamma leaf u qs).bind fun inner =>
      (drift u inner.1).map fun query =>
        let w := weightScale eta alpha t u * ⟪query,q.2⟫
        (referenceDraw d eta alpha gamma u t inner.1 q.2,
          1+w*inner.2.1, w::inner.2.2.1, inner.2.2.2.1+1,
          inner.2.2.2.2 ++ [(u,inner.1)])

/-- The interpreted value, including original counter and trace, is literally the same record. -/
theorem run_skeletonOracle (d : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d) (t : ℝ) (qs : List (StepSeed d)) :
    (run score (skeletonOracle d drift eta alpha gamma leaf t qs)).1 =
      skeleton d (fun u y => (run score (drift u y)).1) eta alpha gamma leaf t qs := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [skeletonOracle,run_bind,run_map,skeleton,ih]

/-- Physical call depth follows the typed instruction supplier, on every raw-reply path. -/
theorem skeletonOracle_exactCalls (d : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d) {T : ℝ}
    (hc : ∀ u ∈ Icc (0:ℝ) T, ∀ y, ExactCalls 1 (drift u y))
    (t : ℝ) (ht : t ≤ T) (qs : List (StepSeed d)) (hv : valid d t qs) :
    ExactCalls qs.length (skeletonOracle d drift eta alpha gamma leaf t qs) := by
  induction qs generalizing t with
  | nil => exact ExactCalls.done _
  | cons q qs ih =>
    have hu : t*(1-(gaussianCoin q.1)^2) ≤ T := hv.2.2.1.le.trans ht
    have hi := ih _ hu hv.2.2.2
    simpa only [skeletonOracle,List.length_cons] using
      hi.bind _ (fun inner => (hc _ ⟨hv.2.1.le,hu⟩ inner.1).map _)

/-- The sole coin and fallback are pure; they issue no oracle instruction. -/
def executeOracle (d m : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (q : Seed d m) : ScoreProgram (Fin d) (Bool × Record d) := by
  classical
  let y := gamma h + Real.sqrt (variance eta alpha h) • q.2.2.2
  exact if valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 then
    (skeletonOracle d drift eta alpha gamma q.2.1 h (List.ofFn q.1)).map fun r =>
      let accepted := decide (gaussianCoin q.2.2.1 ≤ acceptance r.2.1)
      (accepted, (if accepted then r.1 else y), r.2)
  else .done (false,y,1,[],0,[])

theorem run_executeOracle (d m : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ) (gamma : ℝ → E d) (q : Seed d m) :
    (run score (executeOracle d m drift eta alpha h gamma q)).1 =
      execute d m (fun u y => (run score (drift u y)).1) eta alpha h gamma q := by
  classical
  unfold executeOracle execute localStep
  split_ifs <;> simp only [run_map,run_skeletonOracle,run]

theorem executeOracle_exactCalls (d m : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (q : Seed d m)
    (hc : ∀ u ∈ Icc (0:ℝ) h, ∀ y, ExactCalls 1 (drift u y)) :
    ExactCalls (if valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 then m else 0)
      (executeOracle d m drift eta alpha h gamma q) := by
  classical
  unfold executeOracle
  split_ifs with hv
  · simpa only [List.length_ofFn] using
      (skeletonOracle_exactCalls d drift eta alpha gamma q.2.1 hc h le_rfl _ hv.1).map _
  · exact ExactCalls.done _


/-- Physical supplier events in actual inner-to-outer execution order.
The record's local sites and this raw score-event trace are distinct objects. -/
def skeletonTrace (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) (leaf : E d) :
    ℝ → List (StepSeed d) → List (ScoreEvent (Fin d))
  | _, [] => []
  | t, q :: qs =>
      let u := t * (1 - (gaussianCoin q.1)^2)
      let inner := run score (skeletonOracle d drift eta alpha gamma leaf u qs)
      skeletonTrace d drift score eta alpha gamma leaf u qs ++
        (run score (drift u inner.1.1)).2

theorem run_skeletonOracle_trace (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) (leaf : E d) (t : ℝ) (qs : List (StepSeed d)) :
    (run score (skeletonOracle d drift eta alpha gamma leaf t qs)).2 =
      skeletonTrace d drift score eta alpha gamma leaf t qs := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih =>
      simp only [skeletonOracle, run_bind, run_map, skeletonTrace, ih]

/-- Full interpreted pair, without erasing rejected skeleton events. -/
theorem run_executeOracle_full (d m : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ)
    (gamma : ℝ → E d) (q : Seed d m) :
    run score (executeOracle d m drift eta alpha h gamma q) =
      (execute d m (fun u y => (run score (drift u y)).1) eta alpha h gamma q,
       if valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 then
         skeletonTrace d drift score eta alpha gamma q.2.1 h (List.ofFn q.1)
       else []) := by
  apply Prod.ext
  · exact run_executeOracle d m drift score eta alpha h gamma q
  · unfold executeOracle
    split_ifs <;> simp only [run_map, run_skeletonOracle_trace, run]

theorem executeOracle_invalid (d m : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (q : Seed d m)
    (hv : ¬(valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1)) :
    executeOracle d m drift eta alpha h gamma q =
      .done (false, gamma h + Real.sqrt (variance eta alpha h) • q.2.2.2,
        1, [], 0, []) := by
  simp only [executeOracle, ite_eq_right hv]

/-- No supplier premise is necessary at zero depth, even on raw invalid inputs. -/
theorem executeOracle_zero_depth_exactCalls (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (q : Seed d 0) :
    ExactCalls 0 (executeOracle d 0 drift eta alpha h gamma q) := by
  unfold executeOracle
  split_ifs
  · simp only [List.ofFn_zero, skeletonOracle]
    exact (ExactCalls.done _).map _
  · exact ExactCalls.done _

/-- Positive depth at zero horizon fails the original strict-time guard. -/
theorem executeOracle_zero_horizon (d m : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha : ℝ) (gamma : ℝ → E d) (q : Seed d (m + 1)) :
    executeOracle d (m + 1) drift eta alpha 0 gamma q =
      .done (false, gamma 0 + Real.sqrt (variance eta alpha 0) • q.2.2.2,
        1, [], 0, []) := by
  apply executeOracle_invalid
  simp only [List.ofFn_succ, valid, zero_mul, lt_self_iff_false,
    and_false, false_and, not_false_eq_true]


end SqrtDiffusion.Simulation.PhysicalTime

