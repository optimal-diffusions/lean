import SqrtDiffusion.Algorithm.Execution.ApproxPicardProgram
import SqrtDiffusion.Algorithm.Execution.ApproxRowsGeneric

/-! # Actual-execution semantics of the retained approximate-score predictor

The interpreted run of `approxPredictorProgram` (`ApproxPicardProgram.lean`):

* `run_approxPredictorProgram`: the result is the cache `Oracle.EstimateRun`
  (`Oracle.runEstimate` at `(s, z)`) and the stored curve after `K` rounds; the raw trace is the
  cache events followed, round by round, by the events of the nominal slots, all in source order.
* `approxStoredRecurrence`, `approxPicardCurve`: the pure denotation of the stored curve, used for
  the identification only (it is not another oracle call).
* `approxPicardCurve_eq_approxPicardRows` and `run_approxPredictorProgram_eq_approxPicardRows`
  (**headline, unconditional**, for a mesh with the retained hypotheses): the stored curve is the
  retained Picard iteration `eq:approximate-picard-update` in which round `k` applies the realized
  estimate field of that round (`approxRowField`, which reads the Gaussian arrays of round `k`),
  i.e. `approxPicardRows` (`ApproxRowsGeneric.lean`).  `approxPredictorProgram_semantics` bundles
  the run equation, the count and this identification.
* `approxPicardCurve_eq_retainedPicard`: for a *single* field `F` that reproduces the realized
  estimates (`ApproxFieldRealizes`) the stored curve equals `Predictor.retainedPicard`.  **Such an
  `F` exists only for `K_Pic ≤ 1` in general**: at the node `x_0 = s + τ₀` the correction vanishes, so
  every iterate has the same nominal point `(x_0, Z^E(x_0))` while every round computes a fresh
  estimate there (`not_approxFieldRealizes_of_startup_ne`).  The single-field statements are kept
  only for `K ≤ 1` (`approxExists_realizingField_of_le_one`); the stability theory for the
  round-dependent recurrence is in `ApproxRowStability.lean`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

variable {N M : ℕ} (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ)
  (z m : EuclideanSpace ℝ ι) (branch : Oracle.EstimateBranch) (a : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-! ### The slot, round and iteration denotations -/

/-- The centered value of the estimate at a slot: proof denotation of the interpreted result. -/
def approxSlotValue (previous : ApproxStored N M ι) (g : E × E) (i : Fin M) (j : Fin (N + 1)) : E :=
  (Oracle.runEstimate branch (Oracle.normalizedField score) (retainedNode hN mesh i j) a
    (approxStoredEval hN s mesh z m previous (retainedNode hN mesh i j)) g.1 g.2).value -
    retainedCachedMean s m (retainedNode hN mesh i j)

/-- The raw events of a slot: none at a shared endpoint. -/
def approxSlotEvents (previous : ApproxStored N M ι) (g : E × E) (i : Fin M) (j : Fin (N + 1)) :
    List (ScoreEvent ι) :=
  if i.val ≠ 0 ∧ j.val = 0 then [] else
    (Oracle.runEstimate branch (Oracle.normalizedField score) (retainedNode hN mesh i j) a
      (approxStoredEval hN s mesh z m previous (retainedNode hN mesh i j)) g.1 g.2).evaluations.map
      (scoreEvent score)

/-- The nodal data of a round, as the estimates at the unshared slots. -/
def approxRoundData (previous : ApproxStored N M ι) (g : Fin M → Fin (N + 1) → E × E) :
    Fin M → Fin (N + 1) → E :=
  fun i j => approxSlotValue hN s mesh z m branch a score previous
    (g (approxOwner i j).1 (approxOwner i j).2) (approxOwner i j).1 (approxOwner i j).2

/-- The raw events of a round: rows in order, nodes in order within a row. -/
def approxRoundEvents (previous : ApproxStored N M ι) (g : Fin M → Fin (N + 1) → E × E) :
    List (ScoreEvent ι) :=
  (List.ofFn fun i : Fin M => (List.ofFn fun j : Fin (N + 1) =>
    approxSlotEvents hN s mesh z m branch a score previous (g i j) i j).flatten).flatten

/-- The stored curve after `K` rounds, by recursion on the completed previous round. -/
def approxStoredRecurrence (g : ℕ → Fin M → Fin (N + 1) → E × E) : ℕ → ApproxStored N M ι
  | 0 => none
  | K + 1 => some (approxRoundData hN s mesh z m branch a score (approxStoredRecurrence g K) (g K))

/-- The iterate `Z^{[K]}` at a real time. -/
def approxPicardCurve (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) (u : ℝ) : E :=
  approxStoredEval hN s mesh z m (approxStoredRecurrence hN s mesh z m branch a score g K) u

/-- The cached estimate `m̂_s^cache` actually computed at the starting point `(s, z)`. -/
def approxCacheRun (gc : E × E) : Oracle.EstimateRun (ι := ι) :=
  Oracle.runEstimate branch (Oracle.normalizedField score) s a z gc.1 gc.2

theorem approxOwner_of_unshared (i : Fin M) (j : Fin (N + 1)) (hs : ¬ (i.val ≠ 0 ∧ j.val = 0)) :
    approxOwner i j = (i, j) := by
  simp only [approxOwner, hs, ↓reduceIte]

theorem approxOwner_of_shared (i : Fin M) (j : Fin (N + 1)) (hs : i.val ≠ 0 ∧ j.val = 0) :
    approxOwner i j = (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, Fin.last N) := by
  have hc : (i.val ≠ 0 ∧ j.val = 0) = True := eq_true hs
  simp only [approxOwner, hc, ↓reduceIte]

theorem approxRoundData_apply (previous : ApproxStored N M ι) (g : Fin M → Fin (N + 1) → E × E)
    (i : Fin M) (j : Fin (N + 1)) (hs : ¬ (i.val ≠ 0 ∧ j.val = 0)) :
    approxRoundData hN s mesh z m branch a score previous g i j =
      approxSlotValue hN s mesh z m branch a score previous (g i j) i j := by
  unfold approxRoundData
  rw [approxOwner_of_unshared i j hs]

theorem run_approxSlotProgram (previous : ApproxStored N M ι) (g : E × E) (i : Fin M)
    (j : Fin (N + 1)) :
    run score (approxSlotProgram hN s mesh z m branch a previous g i j) =
      (if i.val ≠ 0 ∧ j.val = 0 then 0 else
        approxSlotValue hN s mesh z m branch a score previous g i j,
       approxSlotEvents hN s mesh z m branch a score previous g i j) := by
  unfold approxSlotProgram approxSlotEvents approxSlotValue
  split_ifs with h
  · rfl
  · simp only [run_map, run_approxEstimateProgram]

theorem run_approxRoundDataProgram (previous : ApproxStored N M ι)
    (g : Fin M → Fin (N + 1) → E × E) :
    run score (approxRoundDataProgram hN s mesh z m branch a previous g) =
      (approxRoundData hN s mesh z m branch a score previous g,
        approxRoundEvents hN s mesh z m branch a score previous g) := by
  unfold approxRoundDataProgram approxRoundEvents
  rw [run_map, run_sequence]
  simp only [run_sequence, run_approxSlotProgram]
  refine Prod.ext ?_ rfl
  dsimp only
  funext i j
  have hu := approxOwner_unshared hN i j
  simp only [approxFillShared, approxRoundData, hu, ↓reduceIte]

theorem run_approxRoundProgram (previous : ApproxStored N M ι) (g : Fin M → Fin (N + 1) → E × E) :
    run score (approxRoundProgram hN s mesh z m branch a previous g) =
      (some (approxRoundData hN s mesh z m branch a score previous g),
        approxRoundEvents hN s mesh z m branch a score previous g) := by
  unfold approxRoundProgram
  rw [run_map, run_approxRoundDataProgram]

theorem run_approxIterationsProgram (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) :
    run score (approxIterationsProgram hN s mesh z m branch a g K) =
      (approxStoredRecurrence hN s mesh z m branch a score g K,
        (List.ofFn fun k : Fin K => approxRoundEvents hN s mesh z m branch a score
          (approxStoredRecurrence hN s mesh z m branch a score g k) (g k)).flatten) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [approxIterationsProgram, run_bind, ih, run_approxRoundProgram,
      approxStoredRecurrence]
    rw [List.ofFn_succ_last]
    simp

/-- **Actual-execution semantics of the predictor program.**  The stored result is the computed
cache together with the curve after `K` rounds with that cache; the raw trace is the cache events
followed by the rounds. -/
theorem run_approxPredictorProgram (gc : E × E) (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) :
    run score (approxPredictorProgram hN s mesh z branch a gc g K) =
      ((approxCacheRun s z branch a score gc,
        approxStoredRecurrence hN s mesh z (approxCacheRun s z branch a score gc).value branch a
          score g K),
       (approxCacheRun s z branch a score gc).evaluations.map (scoreEvent score) ++
        (List.ofFn fun k : Fin K => approxRoundEvents hN s mesh z
          (approxCacheRun s z branch a score gc).value branch a score
          (approxStoredRecurrence hN s mesh z (approxCacheRun s z branch a score gc).value
            branch a score g k) (g k)).flatten) := by
  unfold approxPredictorProgram
  rw [run_bind, run_approxEstimateProgram]
  simp only [run_map, run_approxIterationsProgram]
  rfl

theorem approxPredictorProgram_run_length (hM : 0 < M) (gc : E × E)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) :
    (run score (approxPredictorProgram hN s mesh z branch a gc g K)).2.length =
      approxBranchCount branch * (1 + K * (M * N + 1)) :=
  (approxPredictorProgram_exactCalls hN s mesh z branch a hM gc g K).run_length score

/-- The stored curve returned by the program, read at a real time. -/
theorem run_approxPredictorProgram_curve (gc : E × E) (g : ℕ → Fin M → Fin (N + 1) → E × E)
    (K : ℕ) (u : ℝ) :
    let result := (run score (approxPredictorProgram hN s mesh z branch a gc g K)).1
    approxStoredEval hN s mesh z result.1.value result.2 u =
      approxPicardCurve hN s mesh z (approxCacheRun s z branch a score gc).value branch a score
        g K u := by
  rw [run_approxPredictorProgram]
  rfl

theorem run_approxPredictorProgram_cache (gc : E × E) (g : ℕ → Fin M → Fin (N + 1) → E × E)
    (K : ℕ) :
    (run score (approxPredictorProgram hN s mesh z branch a gc g K)).1.1 =
      Oracle.runEstimate branch (Oracle.normalizedField score) s a z gc.1 gc.2 := by
  rw [run_approxPredictorProgram]
  rfl

/-- Every raw answer in the trace is the actual physical score at its recorded query. -/
theorem run_approxPredictorProgram_answers (gc : E × E) (g : ℕ → Fin M → Fin (N + 1) → E × E)
    (K : ℕ) :
    ∀ e ∈ (run score (approxPredictorProgram hN s mesh z branch a gc g K)).2,
      e.2 = score e.1.variance e.1.physicalPoint := run_answers score _

/-! ### Rounds that are not reached are never read -/

theorem approxIterationsProgram_ignores_unused (g g' : ℕ → Fin M → Fin (N + 1) → E × E)
    (K : ℕ) (h : ∀ k < K, g k = g' k) :
    approxIterationsProgram hN s mesh z m branch a g K =
      approxIterationsProgram hN s mesh z m branch a g' K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [approxIterationsProgram]
    rw [ih (fun k hk => h k (by omega)), h K (by omega)]

/-! ### Injectivity of nodal times modulo shared endpoints -/

section Injectivity

variable {h : ℝ} (hm : RetainedMeshHyp s h mesh)

include hm hN

theorem approxOwner_eq_of_node_lt {i i' : Fin M} (hii : i < i') {j j' : Fin (N + 1)}
    (hnode : retainedNode hN mesh i j = retainedNode hN mesh i' j') :
    approxOwner i j = approxOwner i' j' := by
  have hsucc : i.succ ≤ i'.castSucc := by
    rw [Fin.le_def]
    simpa using hii
  have hmono := hm.strictMono.monotone
  have h1 := (retainedNode_mem hm (hN := hN) i j).2
  have h2 := (retainedNode_mem hm (hN := hN) i' j').1
  have h3 := hmono hsucc
  have hA : retainedNode hN mesh i j = mesh i.succ := le_antisymm h1 (by linarith)
  have hB : retainedNode hN mesh i' j' = mesh i'.castSucc := le_antisymm (by linarith) h2
  have hC : mesh i.succ = mesh i'.castSucc := by rw [← hA, ← hB, hnode]
  have hD : i.succ = i'.castSucc := hm.strictMono.injective hC
  have hD' : i'.val = i.val + 1 := by
    have := congrArg Fin.val hD
    simpa using this.symm
  have hj : j = Fin.last N := by
    apply lobattoNode_injective (J := N + 1) (by omega) _ _ (retainedMesh_lt hm i)
    show retainedNode hN mesh i j = retainedNode hN mesh i (Fin.last N)
    rw [hA, retainedNode_last]
  have hj' : j'.val = 0 := by
    have hj0 : j' = ⟨0, by omega⟩ := by
      apply lobattoNode_injective (J := N + 1) (by omega) _ _ (retainedMesh_lt hm i')
      show retainedNode hN mesh i' j' = retainedNode hN mesh i' ⟨0, by omega⟩
      rw [hB, retainedNode_first]
    simp [hj0]
  have hi'0 : i'.val ≠ 0 := by omega
  have hnotshared : ¬ (i.val ≠ 0 ∧ j.val = 0) := by
    rw [hj]
    simp only [Fin.val_last, ne_eq, not_and]
    intro _
    omega
  rw [approxOwner_of_unshared i j hnotshared, approxOwner_of_shared i' j' ⟨hi'0, hj'⟩, hj]
  refine Prod.ext (Fin.ext ?_) rfl
  simp only
  omega

/-- Two slots with the same nominal time have the same owner: distinct subintervals can share
only their common endpoint, which is evaluated once. -/
theorem approxOwner_eq_of_node_eq {i i' : Fin M} {j j' : Fin (N + 1)}
    (hnode : retainedNode hN mesh i j = retainedNode hN mesh i' j') :
    approxOwner i j = approxOwner i' j' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact approxOwner_eq_of_node_lt hN s mesh hm hlt hnode
  · subst heq
    have : j = j' := lobattoNode_injective (J := N + 1) (by omega) _ _ (retainedMesh_lt hm i) hnode
    rw [this]
  · exact (approxOwner_eq_of_node_lt hN s mesh hm hgt hnode.symm).symm

end Injectivity

/-! ### The retained Picard iteration with the realized estimates -/

/-- The estimate field of round `k`: at a node time `u`, the estimate at the nominal point `(u, x)`
with the Gaussian pair of round `k` stored for that node (and `0` away from the nodes, where the
algorithm needs no estimate). -/
def approxRowField (g : ℕ → Fin M → Fin (N + 1) → E × E) (k : ℕ) (u : ℝ) (x : E) : E :=
  if hu : ∃ p : Fin M × Fin (N + 1), retainedNode hN mesh p.1 p.2 = u then
    (Oracle.runEstimate branch (Oracle.normalizedField score) u a x
      (g k (approxOwner (Classical.choose hu).1 (Classical.choose hu).2).1
        (approxOwner (Classical.choose hu).1 (Classical.choose hu).2).2).1
      (g k (approxOwner (Classical.choose hu).1 (Classical.choose hu).2).1
        (approxOwner (Classical.choose hu).1 (Classical.choose hu).2).2).2).value
  else 0

theorem approxRowField_node {h : ℝ} (hm : RetainedMeshHyp s h mesh)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (k : ℕ) (i : Fin M) (j : Fin (N + 1)) (x : E) :
    approxRowField hN mesh branch a score g k (retainedNode hN mesh i j) x =
      (Oracle.runEstimate branch (Oracle.normalizedField score) (retainedNode hN mesh i j) a x
        (g k (approxOwner i j).1 (approxOwner i j).2).1
        (g k (approxOwner i j).1 (approxOwner i j).2).2).value := by
  have hex : ∃ p : Fin M × Fin (N + 1), retainedNode hN mesh p.1 p.2 = retainedNode hN mesh i j :=
    ⟨(i, j), rfl⟩
  simp only [approxRowField, hex, ↓reduceDIte]
  have hsp := Classical.choose_spec hex
  rw [approxOwner_eq_of_node_eq hN s mesh hm hsp]

/-- The nodal data of the realized round are the centered estimates of the round field along the
previous iterate. -/
theorem approxRoundData_eq_retainedNodalData {h : ℝ} (hm : RetainedMeshHyp s h mesh)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (k : ℕ) :
    approxRoundData hN s mesh z m branch a score
        (approxStoredRecurrence hN s mesh z m branch a score g k) (g k) =
      retainedNodalData hN s mesh m (approxRowField hN mesh branch a score g k)
        (approxPicardCurve hN s mesh z m branch a score g k) := by
  funext i j
  unfold retainedNodalData approxRoundData approxSlotValue
  rw [approxRowField_node hN s mesh branch a score hm g k i j]
  have hn := approxOwner_node hN mesh i j
  simp only [hn, approxPicardCurve]

/-- **Headline semantics: the stored curve is the retained Picard iteration with the realized
estimates, round by round** (`approxPicardRows`: round `k` uses its own realized field). -/
theorem approxPicardCurve_eq_approxPicardRows {h : ℝ} (hm : RetainedMeshHyp s h mesh)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) :
    approxPicardCurve hN s mesh z m branch a score g K =
      approxPicardRows hN s mesh z m (approxRowField hN mesh branch a score g) K := by
  induction K with
  | zero => funext u; simp [approxPicardCurve, approxStoredRecurrence, approxPicardRows]
  | succ K ih =>
    funext u
    have hd := approxRoundData_eq_retainedNodalData hN s mesh z m branch a score hm g K
    simp only [approxPicardCurve, approxStoredRecurrence, approxStoredEval_some, approxPicardRows,
      hd]
    rw [← ih]

/-- A single field `F` realizes the program's estimates: along the actual iterates it returns, at
every node of every round `k < K`, the actual estimate computed there with the Gaussian pair of
that node and round.  **This is unsatisfiable in general for `K ≥ 2`** (the nominal point at the
startup node does not change from round to round while the estimates do:
`not_approxFieldRealizes_of_startup_ne`); use `approxPicardRows` instead. -/
def ApproxFieldRealizes (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) (F : ℝ → E → E) : Prop :=
  ∀ k < K, ∀ (i : Fin M) (j : Fin (N + 1)),
    F (retainedNode hN mesh i j) (approxPicardCurve hN s mesh z m branch a score g k
        (retainedNode hN mesh i j)) =
      (Oracle.runEstimate branch (Oracle.normalizedField score) (retainedNode hN mesh i j) a
        (approxPicardCurve hN s mesh z m branch a score g k (retainedNode hN mesh i j))
        (g k (approxOwner i j).1 (approxOwner i j).2).1
        (g k (approxOwner i j).1 (approxOwner i j).2).2).value

/-- Single-field identification (non-vacuous only for `K ≤ 1`, see `ApproxFieldRealizes`): for every
field `F` that realizes the program's estimates, the iterates `Z^{[k]}` stored by the program are
`Predictor.retainedPicard hN s mesh z m F k`, for all `k ≤ K`. -/
theorem approxPicardCurve_eq_retainedPicard (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ)
    (F : ℝ → E → E) (hF : ApproxFieldRealizes hN s mesh z m branch a score g K F) :
    ∀ k ≤ K, approxPicardCurve hN s mesh z m branch a score g k =
      retainedPicard hN s mesh z m F k := by
  intro k
  induction k with
  | zero => intro _; funext u; simp [approxPicardCurve, approxStoredRecurrence, retainedPicard_zero]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hdata : approxRoundData hN s mesh z m branch a score
        (approxStoredRecurrence hN s mesh z m branch a score g k) (g k) =
        retainedNodalData hN s mesh m F (retainedPicard hN s mesh z m F k) := by
      funext i j
      unfold retainedNodalData approxRoundData approxSlotValue
      rw [← ih']
      have hn := approxOwner_node hN mesh i j
      simp only [hn, approxPicardCurve] at hF ⊢
      have := hF k (by omega) i j
      simp only [approxPicardCurve] at this
      rw [this]
    funext u
    rw [retainedPicard_succ, ← hdata]
    rfl

/-- The stored curve returned by the program is the retained Picard curve of the realized
estimates, for the actual cache. -/
theorem run_approxPredictorProgram_eq_retainedPicard (gc : E × E)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) (F : ℝ → E → E)
    (hF : ApproxFieldRealizes hN s mesh z (approxCacheRun s z branch a score gc).value branch a
      score g K F) (u : ℝ) :
    let result := (run score (approxPredictorProgram hN s mesh z branch a gc g K)).1
    result.1.value = (Oracle.runEstimate branch (Oracle.normalizedField score) s a z gc.1 gc.2).value ∧
    approxStoredEval hN s mesh z result.1.value result.2 u =
      retainedPicard hN s mesh z result.1.value F K u := by
  rw [run_approxPredictorProgram]
  refine ⟨rfl, ?_⟩
  have := approxPicardCurve_eq_retainedPicard hN s mesh z _ branch a score g K F hF K le_rfl
  exact congrFun this u

/-- Existence of a realizing field: it suffices that the realized estimates agree at nominal
points of different rounds that coincide (within one round they agree automatically). -/
theorem approxExists_realizingField {h : ℝ} (hm : RetainedMeshHyp s h mesh)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ)
    (hcons : ∀ k < K, ∀ k' < K, k ≠ k' → ∀ (i i' : Fin M) (j j' : Fin (N + 1)),
      retainedNode hN mesh i j = retainedNode hN mesh i' j' →
      approxPicardCurve hN s mesh z m branch a score g k (retainedNode hN mesh i j) =
        approxPicardCurve hN s mesh z m branch a score g k' (retainedNode hN mesh i' j') →
      (Oracle.runEstimate branch (Oracle.normalizedField score) (retainedNode hN mesh i j) a
        (approxPicardCurve hN s mesh z m branch a score g k (retainedNode hN mesh i j))
        (g k (approxOwner i j).1 (approxOwner i j).2).1
        (g k (approxOwner i j).1 (approxOwner i j).2).2).value =
      (Oracle.runEstimate branch (Oracle.normalizedField score) (retainedNode hN mesh i' j') a
        (approxPicardCurve hN s mesh z m branch a score g k' (retainedNode hN mesh i' j'))
        (g k' (approxOwner i' j').1 (approxOwner i' j').2).1
        (g k' (approxOwner i' j').1 (approxOwner i' j').2).2).value) :
    ∃ F : ℝ → E → E, ApproxFieldRealizes hN s mesh z m branch a score g K F := by
  classical
  let V : ℕ × (Fin M × Fin (N + 1)) → E := fun q =>
    (Oracle.runEstimate branch (Oracle.normalizedField score) (retainedNode hN mesh q.2.1 q.2.2) a
      (approxPicardCurve hN s mesh z m branch a score g q.1 (retainedNode hN mesh q.2.1 q.2.2))
      (g q.1 (approxOwner q.2.1 q.2.2).1 (approxOwner q.2.1 q.2.2).2).1
      (g q.1 (approxOwner q.2.1 q.2.2).1 (approxOwner q.2.1 q.2.2).2).2).value
  let F : ℝ → E → E := fun u x =>
    if hq : ∃ q : ℕ × (Fin M × Fin (N + 1)), q.1 < K ∧
        retainedNode hN mesh q.2.1 q.2.2 = u ∧
        approxPicardCurve hN s mesh z m branch a score g q.1 (retainedNode hN mesh q.2.1 q.2.2) = x
    then V (Classical.choose hq) else 0
  refine ⟨F, ?_⟩
  intro k hk i j
  have hq : ∃ q : ℕ × (Fin M × Fin (N + 1)), q.1 < K ∧
      retainedNode hN mesh q.2.1 q.2.2 = retainedNode hN mesh i j ∧
      approxPicardCurve hN s mesh z m branch a score g q.1 (retainedNode hN mesh q.2.1 q.2.2) =
        approxPicardCurve hN s mesh z m branch a score g k (retainedNode hN mesh i j) :=
    ⟨(k, (i, j)), hk, rfl, rfl⟩
  show F _ _ = V (k, (i, j))
  simp only [F, hq, ↓reduceDIte]
  obtain ⟨hq1, hq2, hq3⟩ := Classical.choose_spec hq
  generalize Classical.choose hq = q at hq1 hq2 hq3
  obtain ⟨k', i', j'⟩ := q
  simp only at hq1 hq2 hq3
  by_cases hkk : k' = k
  · -- same round: coinciding nodes have the same owner, hence the same Gaussians
    subst hkk
    have hown := approxOwner_eq_of_node_eq hN s mesh hm hq2
    simp only [V]
    rw [hown, hq2]
  · exact hcons k' hq1 k hk hkk i' i j' j hq2 hq3

/-- For `K ≤ 1` there is one round and a realizing field always exists. -/
theorem approxExists_realizingField_of_le_one {h : ℝ} (hm : RetainedMeshHyp s h mesh)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) (hK : K ≤ 1) :
    ∃ F : ℝ → E → E, ApproxFieldRealizes hN s mesh z m branch a score g K F :=
  approxExists_realizingField hN s mesh z m branch a score hm g K
    (fun k hk k' hk' hkk => absurd (by omega : k = k') hkk)

/-- On the startup interval every iterate `k ≥ 1` keeps the Euler curve, so all iterates agree
there. -/
theorem approxPicardCurve_of_le_startup {h : ℝ} (hm : RetainedMeshHyp s h mesh)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (k : ℕ) {u : ℝ} (hu : u ≤ mesh 0) :
    approxPicardCurve hN s mesh z m branch a score g k u = directEulerCurve s z m u := by
  cases k with
  | zero => simp [approxPicardCurve, approxStoredRecurrence]
  | succ k =>
    simp only [approxPicardCurve, approxStoredRecurrence, approxStoredEval_some]
    rw [retainedCorrection_of_le_startup hm _ hu, add_zero]

/-- **Obstruction to a single field.**  At the first node of the first subinterval
(`u = x_0 = s + τ₀`) the nominal point `(x_0, Z^E(x_0))` is the same in every round, so if two rounds
return different estimates there, no field `F u x` realizes the program for `K ≥ 2`. -/
theorem not_approxFieldRealizes_of_startup_ne {h : ℝ} (hm : RetainedMeshHyp s h mesh)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) (hK : 2 ≤ K) (i : Fin M) (hi : i.val = 0)
    (j : Fin (N + 1)) (hj : j.val = 0)
    (hne : (Oracle.runEstimate branch (Oracle.normalizedField score) (retainedNode hN mesh i j) a
        (approxPicardCurve hN s mesh z m branch a score g 0 (retainedNode hN mesh i j))
        (g 0 (approxOwner i j).1 (approxOwner i j).2).1
        (g 0 (approxOwner i j).1 (approxOwner i j).2).2).value ≠
      (Oracle.runEstimate branch (Oracle.normalizedField score) (retainedNode hN mesh i j) a
        (approxPicardCurve hN s mesh z m branch a score g 1 (retainedNode hN mesh i j))
        (g 1 (approxOwner i j).1 (approxOwner i j).2).1
        (g 1 (approxOwner i j).1 (approxOwner i j).2).2).value)
    (F : ℝ → E → E) : ¬ ApproxFieldRealizes hN s mesh z m branch a score g K F := by
  intro hF
  have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
  have hnode : retainedNode hN mesh i j = mesh 0 := by
    rw [hj0, retainedNode_first]
    congr 1
    exact Fin.ext (by simpa using hi)
  have hc : approxPicardCurve hN s mesh z m branch a score g 0 (retainedNode hN mesh i j) =
      approxPicardCurve hN s mesh z m branch a score g 1 (retainedNode hN mesh i j) := by
    rw [approxPicardCurve_of_le_startup hN s mesh z m branch a score hm g 0 (hnode ▸ le_rfl),
      approxPicardCurve_of_le_startup hN s mesh z m branch a score hm g 1 (hnode ▸ le_rfl)]
  apply hne
  rw [← hF 0 (by omega) i j, ← hF 1 (by omega) i j, hc]

/-- **Headline: the program returns the retained Picard iteration with the realized per-round
estimates**, for the actual cache. -/
theorem run_approxPredictorProgram_eq_approxPicardRows {h : ℝ} (hm : RetainedMeshHyp s h mesh)
    (gc : E × E) (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) (u : ℝ) :
    let result := (run score (approxPredictorProgram hN s mesh z branch a gc g K)).1
    result.1.value = (Oracle.runEstimate branch (Oracle.normalizedField score) s a z gc.1 gc.2).value ∧
    approxStoredEval hN s mesh z result.1.value result.2 u =
      approxPicardRows hN s mesh z result.1.value (approxRowField hN mesh branch a score g) K u := by
  rw [run_approxPredictorProgram]
  refine ⟨rfl, ?_⟩
  have := approxPicardCurve_eq_approxPicardRows hN s mesh z
    (approxCacheRun s z branch a score gc).value branch a score hm g K
  exact congrFun this u

/-- **Actual-execution semantics of the retained predictor program**, bundled: the interpreted run
(result and full raw trace in source order), the exact number of score evaluations, and the
identification of the stored curve with the per-round retained Picard iteration. -/
theorem approxPredictorProgram_semantics {h : ℝ} (hm : RetainedMeshHyp s h mesh) (hM : 0 < M)
    (gc : E × E) (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) :
    ExactCalls (approxBranchCount branch * (1 + K * (M * N + 1)))
      (approxPredictorProgram hN s mesh z branch a gc g K) ∧
    (run score (approxPredictorProgram hN s mesh z branch a gc g K)).2.length =
      approxBranchCount branch * (1 + K * (M * N + 1)) ∧
    (run score (approxPredictorProgram hN s mesh z branch a gc g K)).1.1 =
      approxCacheRun s z branch a score gc ∧
    ∀ u, approxStoredEval hN s mesh z
        (run score (approxPredictorProgram hN s mesh z branch a gc g K)).1.1.value
        (run score (approxPredictorProgram hN s mesh z branch a gc g K)).1.2 u =
      approxPicardRows hN s mesh z (approxCacheRun s z branch a score gc).value
        (approxRowField hN mesh branch a score g) K u := by
  refine ⟨approxPredictorProgram_exactCalls hN s mesh z branch a hM gc g K,
    approxPredictorProgram_run_length hN s mesh z branch a score hM gc g K, ?_, ?_⟩
  · rw [run_approxPredictorProgram]
  · intro u
    have := (run_approxPredictorProgram_eq_approxPicardRows hN s mesh z branch a score hm gc g K u).2
    rw [run_approxPredictorProgram] at this ⊢
    exact this

end SqrtDiffusion.Algorithm.Execution
