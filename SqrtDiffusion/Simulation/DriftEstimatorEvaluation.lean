import SqrtDiffusion.Simulation.SharedEndpointIncrements
import SqrtDiffusion.Simulation.GaussianCoin
import SqrtDiffusion.Simulation.FiniteAttempts
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Actual counted drift-query interpreter

Each recursive fold binds a counted query once, before processing its tail.
Values, counts and traces come from that same fold. No estimator law, moment,
unbiasedness or desired execution count is an input field.
-/

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Finite lists carry the canonical disjoint-union measurable structure of all
finite coordinate products. The explicit coproduct formula is definitionally
identical to the generic T8 recorded-list space, so both APIs remain usable when
their modules are imported together. No trace data are quotiented or erased. -/
instance driftListMeasurableSpace {α : Type*} [MeasurableSpace α] : MeasurableSpace (List α) :=
  ⨅ n : ℕ, MeasurableSpace.map (List.ofFn : (Fin n → α) → List α) inferInstance

def driftListMeasurableEquiv (α : Type*) [MeasurableSpace α] :
    List α ≃ᵐ ((n : ℕ) × (Fin n → α)) where
  toEquiv := List.equivSigmaTuple
  measurable_toFun := by
    intro A hA
    change @MeasurableSet _ (⨅ n : ℕ, MeasurableSpace.map
      (List.ofFn : (Fin n → α) → List α) inferInstance) _
    rw [MeasurableSpace.measurableSet_iInf]
    intro n
    have he (v : Fin n → α) : List.equivSigmaTuple (List.ofFn v) = ⟨n, v⟩ :=
      List.equivSigmaTuple.apply_symm_apply ⟨n, v⟩
    have hmk : Measurable (fun v : Fin n → α => (⟨n, v⟩ : Σ k, Fin k → α)) := by
      apply Measurable.of_le_map
      exact iInf_le _ n
    change MeasurableSet ((fun v : Fin n → α => List.equivSigmaTuple (List.ofFn v)) ⁻¹' A)
    simpa only [he] using hmk hA
  measurable_invFun := by
    intro A hA
    change @MeasurableSet _ (⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance) _
    rw [MeasurableSpace.measurableSet_iInf]
    change @MeasurableSet _ (⨅ n : ℕ, MeasurableSpace.map
      (List.ofFn : (Fin n → α) → List α) inferInstance) A at hA
    rw [MeasurableSpace.measurableSet_iInf] at hA
    exact hA


lemma measurable_driftList_ofFn {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (List.ofFn : (Fin n → α) → List α) := by
  have hσ : Measurable (@Sigma.mk ℕ (fun k => Fin k → α) n) :=
    by
      rw [measurable_iff_le_map]
      exact iInf_le (fun k => MeasurableSpace.map (@Sigma.mk ℕ (fun k => Fin k → α) k)
        (inferInstance : MeasurableSpace (Fin k → α))) n
  exact (driftListMeasurableEquiv α).symm.measurable.comp hσ

abbrev DriftFunction (d : ℕ) := ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

abbrev DriftSite (d : ℕ) := ℕ × ℝ × EuclideanSpace ℝ (Fin d)
abbrev DriftOrderResult (d : ℕ) := ℝ × ℕ × List (DriftSite d)
abbrev DriftFamilyResult (d r : ℕ) := List ℝ × ℝ × ℕ × List (Fin r × DriftSite d)
abbrev DriftBaseResult (d r : ℕ) := EuclideanSpace ℝ (Fin d) × DriftFamilyResult d r
abbrev DriftAttemptResult (d r : ℕ) := DriftBaseResult d r × Bool × EuclideanSpace ℝ (Fin d)

/-- The sole drift-query primitive returns its value and one charged invocation. -/
def driftQuery (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) × ℕ := (f t z,1)

/-- The complete increments from an arbitrary returned order and literal endpoint. -/
def driftOrderIncrements (d n : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (q : RandomTimeBridgeOutput d n) : BridgeVectorSeed d (n+1) :=
  let τ := bridgeGrid n h q.1
  let v := bridgeCompletePoints n x y q.2
  fun k => (Real.sqrt (2*(τ k.succ-τ k.castSucc)))⁻¹ • (v k.succ-v k.castSucc)

/-- The internal site uses its forward increment `j.succ`, never the initial increment. -/
def driftOrderFold (d n : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : RandomTimeBridgeOutput d n) (K : BridgeVectorSeed d (n+1)) :
    List (Fin n) → DriftOrderResult d
  | [] => (1,0,[])
  | j :: js =>
    let query := driftQuery d f (q.1 j) (q.2 j)
    let tail := driftOrderFold d n f q K js
    (⟪query.1, K j.succ⟫ / Real.sqrt 2 * tail.1,
      query.2 + tail.2.1, (j.val,q.1 j,q.2 j) :: tail.2.2)

lemma driftOrderFold_formula (d n : ℕ) (f : DriftFunction d) (q : RandomTimeBridgeOutput d n)
    (K : BridgeVectorSeed d (n+1)) (js : List (Fin n)) :
    (driftOrderFold d n f q K js).1 =
      (js.map fun j => ⟪f (q.1 j) (q.2 j), K j.succ⟫ / Real.sqrt 2).prod := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [driftOrderFold, driftQuery, ih]

lemma driftOrderFold_count (d n : ℕ) (f : DriftFunction d) (q : RandomTimeBridgeOutput d n)
    (K : BridgeVectorSeed d (n+1)) (js : List (Fin n)) :
    (driftOrderFold d n f q K js).2.1 = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [driftOrderFold, driftQuery, ih, Nat.add_comm]

lemma driftOrderFold_trace (d n : ℕ) (f : DriftFunction d) (q : RandomTimeBridgeOutput d n)
    (K : BridgeVectorSeed d (n+1)) (js : List (Fin n)) :
    (driftOrderFold d n f q K js).2.2 = js.map (fun j => (j.val,q.1 j,q.2 j)) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [driftOrderFold, ih]

/-- The gamma coefficient multiplies the value of the actual query fold. -/
def driftOrderEval (d n : ℕ) (f : DriftFunction d) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (q : RandomTimeBridgeOutput d n) : DriftOrderResult d :=
  let result := driftOrderFold d n f q (driftOrderIncrements d n h x y q) (List.ofFn id)
  (simplexNormalizer n h * result.1, result.2)

theorem driftOrderEval_formula (d n : ℕ) (f : DriftFunction d) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (q : RandomTimeBridgeOutput d n) :
    (driftOrderEval d n f h x y q).1 = simplexNormalizer n h *
      ∏ j : Fin n, ⟪f (q.1 j) (q.2 j), driftOrderIncrements d n h x y q j.succ⟫ / Real.sqrt 2 := by
  simp [driftOrderEval, driftOrderFold_formula, List.map_ofFn, List.prod_ofFn]

theorem driftOrderEval_count (d n : ℕ) (f : DriftFunction d) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (q : RandomTimeBridgeOutput d n) : (driftOrderEval d n f h x y q).2.1 = n := by
  simp [driftOrderEval, driftOrderFold_count]

theorem driftOrderEval_trace (d n : ℕ) (f : DriftFunction d) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (q : RandomTimeBridgeOutput d n) : (driftOrderEval d n f h x y q).2.2 =
      List.ofFn (fun j : Fin n => (j.val,q.1 j,q.2 j)) := by
  simp [driftOrderEval, driftOrderFold_trace, List.map_ofFn]

@[simp] theorem driftOrderEval_zero (d : ℕ) (f : DriftFunction d) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (q : RandomTimeBridgeOutput d 0) : driftOrderEval d 0 f h x y q = (1,0,[]) := by
  simp [driftOrderEval, driftOrderFold]

/-- Each order evaluation is bound once; the family index keeps duplicate orders distinct. -/
def driftFamilyFold (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : SharedOrders d ν) : List (Fin r) → DriftFamilyResult d r
  | [] => ([],0,0,[])
  | i :: is =>
    let term := driftOrderEval d (ν i) f h x y (q i)
    let tail := driftFamilyFold d ν f h x y q is
    (term.1 :: tail.1, term.1 + tail.2.1, term.2.1 + tail.2.2.1,
      term.2.2.map (fun site => (i,site)) ++ tail.2.2.2)

lemma driftFamilyFold_terms (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : SharedOrders d ν) (is : List (Fin r)) :
    (driftFamilyFold d ν f h x y q is).1 =
      is.map (fun i => (driftOrderEval d (ν i) f h x y (q i)).1) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [driftFamilyFold, ih]

lemma driftFamilyFold_sum (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : SharedOrders d ν) (is : List (Fin r)) :
    (driftFamilyFold d ν f h x y q is).2.1 =
      (is.map (fun i => (driftOrderEval d (ν i) f h x y (q i)).1)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [driftFamilyFold, ih]

lemma driftFamilyFold_count (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : SharedOrders d ν) (is : List (Fin r)) :
    (driftFamilyFold d ν f h x y q is).2.2.1 = (is.map ν).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [driftFamilyFold, driftOrderEval_count, ih]

lemma driftFamilyFold_trace_length (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : SharedOrders d ν) (is : List (Fin r)) :
    (driftFamilyFold d ν f h x y q is).2.2.2.length = (is.map ν).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [driftFamilyFold, driftOrderEval_trace, ih]

/-- Fixed invalid record: no queries, zero terms/statistic, starting endpoint. -/
def driftInvalid (d r : ℕ) (x : EuclideanSpace ℝ (Fin d)) : DriftBaseResult d r :=
  (x, List.replicate r 0, 0, 0, [])

/-- Raw full-family validity is checked before any drift-query fold is reached. -/
def driftBaseEstimator (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (s : SharedSeed d ν) :
    DriftBaseResult d r := by
  classical
  exact if sharedValid d ν h s.2 then
    let batch := sharedBatch d ν h x F s
    let result := driftFamilyFold d ν f h x batch.1 batch.2 (List.ofFn id)
    (batch.1, result.1, 1+result.2.1, result.2.2)
  else driftInvalid d r x

lemma driftBaseEstimator_of_invalid {d r : ℕ} {ν : Fin r → ℕ} (f : DriftFunction d) {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : ¬sharedValid d ν h s.2) : driftBaseEstimator d ν f h x F s = driftInvalid d r x := by
  simp [driftBaseEstimator, hs]

theorem driftBaseEstimator_formula {d r : ℕ} {ν : Fin r → ℕ} (f : DriftFunction d) {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) : (driftBaseEstimator d ν f h x F s).2.2.1 =
      1 + ∑ i, (driftOrderEval d (ν i) f h x (sharedBatch d ν h x F s).1
        ((sharedBatch d ν h x F s).2 i)).1 := by
  simp [driftBaseEstimator, hs, driftFamilyFold_sum, List.map_ofFn, List.sum_ofFn]

theorem driftBaseEstimator_count {d r : ℕ} {ν : Fin r → ℕ} (f : DriftFunction d) {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) : (driftBaseEstimator d ν f h x F s).2.2.2.1 = ∑ i, ν i := by
  simp [driftBaseEstimator, hs, driftFamilyFold_count, List.map_ofFn, List.sum_ofFn]

theorem driftBaseEstimator_trace_length {d r : ℕ} {ν : Fin r → ℕ} (f : DriftFunction d) {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) : (driftBaseEstimator d ν f h x F s).2.2.2.2.length = ∑ i, ν i := by
  simp [driftBaseEstimator, hs, driftFamilyFold_trace_length, List.map_ofFn, List.sum_ofFn]

/-- Both raw guards precede the single bound base evaluation. Invalid zero coins reject. -/
def driftAttempt (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (p : SharedSeed d ν × GaussianCoinSeed) :
    DriftAttemptResult d r := by
  classical
  exact if sharedValid d ν h p.1.2 ∧ gaussianCoinValid p.2 then
    let result := driftBaseEstimator d ν f h x F p.1
    let accept := decide (gaussianCoin p.2 ≤ clippedAcceptance result.2.2.1)
    (result, accept, if accept then result.1 else x)
  else (driftInvalid d r x, false, x)

lemma driftAttempt_of_invalid {d r : ℕ} {ν : Fin r → ℕ} (f : DriftFunction d) {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) {p : SharedSeed d ν × GaussianCoinSeed}
    (hp : ¬(sharedValid d ν h p.1.2 ∧ gaussianCoinValid p.2)) :
    driftAttempt d ν f h x F p = (driftInvalid d r x,false,x) := by
  simp [driftAttempt, hp]

theorem driftAttempt_count_le (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (p : SharedSeed d ν × GaussianCoinSeed) :
    (driftAttempt d ν f h x F p).1.2.2.2.1 ≤ ∑ i, ν i := by
  classical
  by_cases hp : sharedValid d ν h p.1.2 ∧ gaussianCoinValid p.2
  · simp [driftAttempt, hp, driftBaseEstimator_count f x F hp.1]
  · simp [driftAttempt_of_invalid f x F hp, driftInvalid]

end SqrtDiffusion.Simulation
