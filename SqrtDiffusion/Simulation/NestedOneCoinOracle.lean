import SqrtDiffusion.Simulation.NestedOneCoinRecord
import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedDrift

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution ScoreProgram
attribute [local instance] Classical.propDecidable

/-- Typed physical-oracle execution of the same backwards skeleton. -/
def skeletonOracle (d : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta : ℝ) (x leaf : E d) : ℝ → List (StepSeed d) → ScoreProgram (Fin d) (Record d)
  | t, [] => .done (x + Real.sqrt (2*eta*t) • leaf, 1, [], 0, [])
  | t, q :: qs =>
    let u := t * (1 - (gaussianCoin q.1)^2)
    (skeletonOracle d drift eta x leaf u qs).bind fun inner =>
      (drift u inner.1).map fun query =>
        let w := Real.sqrt (2*t/eta) * ⟪query,q.2⟫
        (inner.1 + Real.sqrt (2*eta*(t-u)) • q.2,
          1+w*inner.2.1, w::inner.2.2.1, inner.2.2.2.1+1,
          inner.2.2.2.2 ++ [(u,inner.1)])

/-- The interpreted value, including original counter and trace, is literally the same record. -/
theorem run_skeletonOracle (d : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta : ℝ) (x leaf : E d) (t : ℝ) (qs : List (StepSeed d)) :
    (run score (skeletonOracle d drift eta x leaf t qs)).1 =
      skeleton d (fun u y => (run score (drift u y)).1) eta x leaf t qs := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [skeletonOracle,run_bind,run_map,skeleton,ih]

/-- Physical call depth follows the typed instruction supplier, on every raw-reply path. -/
theorem skeletonOracle_exactCalls (d : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta : ℝ) (x leaf : E d) {T : ℝ}
    (hc : ∀ u ∈ Icc (0:ℝ) T, ∀ y, ExactCalls 1 (drift u y))
    (t : ℝ) (ht : t ≤ T) (qs : List (StepSeed d)) (hv : valid d t qs) :
    ExactCalls qs.length (skeletonOracle d drift eta x leaf t qs) := by
  induction qs generalizing t with
  | nil => exact ExactCalls.done _
  | cons q qs ih =>
    have hu : t*(1-(gaussianCoin q.1)^2) ≤ T := hv.2.2.1.le.trans ht
    have hi := ih _ hu hv.2.2.2
    simpa only [skeletonOracle,List.length_cons] using
      hi.bind _ (fun inner => (hc _ ⟨hv.2.1.le,hu⟩ inner.1).map _)

/-- The sole coin and fallback are pure; they issue no oracle instruction. -/
def executeOracle (d m : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta h : ℝ) (x : E d) (q : Seed d m) : ScoreProgram (Fin d) (Bool × Record d) := by
  classical
  let y := x + Real.sqrt (2*eta*h) • q.2.2.2
  exact if valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 then
    (skeletonOracle d drift eta x q.2.1 h (List.ofFn q.1)).map fun r =>
      let accepted := decide (gaussianCoin q.2.2.1 ≤ acceptance r.2.1)
      (accepted, (if accepted then r.1 else y), r.2)
  else .done (false,y,1,[],0,[])

theorem run_executeOracle (d m : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta h : ℝ) (x : E d) (q : Seed d m) :
    (run score (executeOracle d m drift eta h x q)).1 =
      execute d m (fun u y => (run score (drift u y)).1) eta h x q := by
  classical
  unfold executeOracle execute localStep
  split_ifs <;> simp only [run_map,run_skeletonOracle,run]

theorem executeOracle_exactCalls (d m : ℕ) (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta h : ℝ) (x : E d) (q : Seed d m)
    (hc : ∀ u ∈ Icc (0:ℝ) h, ∀ y, ExactCalls 1 (drift u y)) :
    ExactCalls (if valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 then m else 0)
      (executeOracle d m drift eta h x q) := by
  classical
  unfold executeOracle
  split_ifs with hv
  · simpa only [List.length_ofFn] using
      (skeletonOracle_exactCalls d drift eta x q.2.1 hc h le_rfl _ hv.1).map _
  · exact ExactCalls.done _

end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution ScoreProgram
attribute [local instance] Classical.propDecidable

/-- The literal v3 retarded drift supplies the typed nested-skeleton executor. -/
def correctorExecute (d M : ℕ) {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z mean : E d) (stored : CorrectorStored J (Fin d)) (t : ℝ) (x : E d)
    (q : Seed d M) : ScoreProgram (Fin d) (Bool × Record d) :=
  executeOracle d M (CorrectorV3.driftProgram hJ s h eta R z mean stored) eta t x q

/-- Full interpreted output agrees with the literal record construction, retaining its statistic. -/
theorem run_correctorExecute (d M : ℕ) {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z mean : E d) (stored : CorrectorStored J (Fin d)) (t : ℝ) (x : E d)
    (q : Seed d M) (score : ℝ → E d → E d) :
    (run score (correctorExecute d M hJ s h eta R z mean stored t x q)).1 =
      execute d M (fun u y => (run score
        (CorrectorV3.driftProgram hJ s h eta R z mean stored u y)).1) eta t x q :=
  run_executeOracle ..

/-- This is a physical score-instruction depth theorem, valid for every possible oracle reply. -/
theorem correctorExecute_exactCalls (d M : ℕ) {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z mean : E d) (stored : CorrectorStored J (Fin d)) (t : ℝ) (x : E d)
    (q : Seed d M) (ht : t ≤ correctorClock eta h) :
    ExactCalls (if valid d t (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 then M else 0)
      (correctorExecute d M hJ s h eta R z mean stored t x q) := by
  apply executeOracle_exactCalls
  intro u hu y
  have hg : u ∈ Icc (0:ℝ) (correctorClock eta h) := ⟨hu.1,hu.2.trans ht⟩
  simpa only [ite_eq_left hg] using
    CorrectorV3.driftProgram_exactCalls hJ s h eta R z mean stored u y

/-- Actual interpreter trace length is at most M on every raw Gaussian seed. -/
theorem correctorExecute_calls_le (d M : ℕ) {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z mean : E d) (stored : CorrectorStored J (Fin d)) (t : ℝ) (x : E d)
    (q : Seed d M) (ht : t ≤ correctorClock eta h) (score : ℝ → E d → E d) :
    (run score (correctorExecute d M hJ s h eta R z mean stored t x q)).2.length ≤ M := by
  rw [(correctorExecute_exactCalls d M hJ s h eta R z mean stored t x q ht).run_length score]
  split_ifs <;> omega

/-- The literal positive-horizon seed law uses exactly M physical score instructions almost surely. -/
theorem correctorExecute_calls_ae (d M : ℕ) {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z mean : E d) (stored : CorrectorStored J (Fin d)) (t : ℝ) (x : E d)
    (ht : t ≤ correctorClock eta h) (ht0 : 0 < t) (score : ℝ → E d → E d) :
    ∀ᵐ q ∂seedLaw d M,
      (run score (correctorExecute d M hJ s h eta R z mean stored t x q)).2.length = M := by
  filter_upwards [execute_valid_ae d M ht0] with q hq
  simpa only [ite_eq_left hq] using
    (correctorExecute_exactCalls d M hJ s h eta R z mean stored t x q ht).run_length score

end SqrtDiffusion.Simulation.OneCoin
