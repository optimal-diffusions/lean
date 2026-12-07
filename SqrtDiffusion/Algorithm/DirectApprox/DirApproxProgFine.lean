import SqrtDiffusion.Algorithm.Execution.ApproxEstimateProgram
import SqrtDiffusion.Algorithm.Execution.FinePredictorProgram

/-! # The single-panel fine step with approximate scores (Algorithm `approximate-fine-step`)

Latest `main_upper_v2`, Appendix `sec:approximate-predictor-construction` and Algorithm
`alg:approximate-fine-step`.  A fine local step runs no test and never fails.  It

1. computes the cache `m̂_s^cache`, the estimate `m̂^est = m̂^anc` at `(s, z)` (fine branch of
   `Oracle.runEstimate`: one score evaluation);
2. performs `K_Pic` rounds of the single-panel update `eq:direct-fine-update` with `J` Chebyshev--Lobatto
   nodes on `[s, s + h]`.  Round `k` reads the whole previous stored curve `Z^{[k]}`, computes one
   estimate (fine branch, one evaluation) at the nominal point `(u_j, Z^{[k]}(u_j))` of each node
   `j = 1, …, J - 1`, with fresh Gaussians, and forms the centered nodal data
   `f^{[k]}(u_j) = m̂^est(Z^{[k]}_{u_j}) - e^{u_j - s} m̂_s^cache`.  The starting node uses the cache,
   `f^{[k]}(s) = 0`, with no new score evaluation.

The stored curve is `Z^E + directFineNodalIntegral` of the stored data (`fineStoredEval`).  The program
has no score argument; `run score` is the interpreter.  The reverse SDE step is not part of it.

Main statements: `run_dirApproxFineProgram` (result and raw trace), `dirApproxFineProgram_exactCalls`
(`1 + K (J - 1)` evaluations), `dirApproxFineCurve_eq_rows` (the stored curve equals the *per-round*
direct recurrence `dirApproxFineRowsCurve`, built from `Predictor.directFineUpdate` with round-dependent
fields, unconditionally for `0 < h`), `dirApproxFineProgram_ignores_second_draws`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### Per-round semantic target (generic normed space) -/

section Rows
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : ℕ}

/-- **Per-round direct fine recurrence.**  `Z^{[0]} = Z^E` and
`Z^{[k+1]} = directFineUpdate (F k) Z^{[k]}`, where round `k` has its own nodal field `F k`
(the realized estimates of that round). -/
def dirApproxFineRowsCurve (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (F : ℕ → ℝ → V → V) : ℕ → ℝ → V
  | 0 => directEulerCurve s z m
  | k + 1 => directFineUpdate hJ s h z m (F k) (dirApproxFineRowsCurve hJ s h z m F k)

theorem dirApproxFineRowsCurve_zero (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (F : ℕ → ℝ → V → V) :
    dirApproxFineRowsCurve hJ s h z m F 0 = directEulerCurve s z m := rfl

theorem dirApproxFineRowsCurve_succ (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (F : ℕ → ℝ → V → V) (k : ℕ) :
    dirApproxFineRowsCurve hJ s h z m F (k + 1) =
      directFineUpdate hJ s h z m (F k) (dirApproxFineRowsCurve hJ s h z m F k) := rfl

/-- A round-independent field recovers the existing deterministic recurrence. -/
theorem dirApproxFineRowsCurve_const (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (F : ℝ → V → V) (k : ℕ) :
    dirApproxFineRowsCurve hJ s h z m (fun _ => F) k = directFinePicard hJ s h z m F k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dirApproxFineRowsCurve_succ, directFinePicard, ih]

end Rows

/-! ### Programs -/

variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι) (a : ℝ)

/-- The estimate at the fresh node `j` of the single panel, centered by the rescaled cache. -/
def dirApproxFineSlotProgram (previous : FineStored J ι) (g : E × E) (j : Fin (J - 1)) :
    ScoreProgram ι E :=
  (approxEstimateProgram .fine (fineNode hJ s h j) a
      (fineStoredEval hJ s h z m previous (fineNode hJ s h j)) g.1 g.2).map
    fun r : Oracle.EstimateRun (ι := ι) => r.value - Real.exp (fineNode hJ s h j - s) • m

/-- One round: all `J - 1` fresh estimates are computed from the previous stored curve, then the cached
zero is inserted at the starting node and the new curve is stored. -/
def dirApproxFineRoundProgram (previous : FineStored J ι) (g : Fin (J - 1) → E × E) :
    ScoreProgram ι (FineStored J ι) :=
  (ScoreProgram.sequence (J - 1) fun j => dirApproxFineSlotProgram hJ s h z m a previous (g j) j).map
    fun values => some (fillFineNodes values)

/-- `K` rounds, the latest round last; round `k` reads the array `g k` only. -/
def dirApproxFineIterationsProgram (g : ℕ → Fin (J - 1) → E × E) :
    ℕ → ScoreProgram ι (FineStored J ι)
  | 0 => .done none
  | K + 1 => (dirApproxFineIterationsProgram g K).bind
      (fun previous => dirApproxFineRoundProgram hJ s h z m a previous (g K))

/-- **Algorithm `approximate-fine-step`, without the reverse SDE step**: the cache (the anchor estimate
at `(s, z)`, one evaluation) and `K` rounds of the single-panel update with fine estimates. -/
def dirApproxFineProgram (gc : E × E) (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) :
    ScoreProgram ι (Oracle.EstimateRun (ι := ι) × FineStored J ι) :=
  (approxEstimateProgram .fine s a z gc.1 gc.2).bind fun cache =>
    (dirApproxFineIterationsProgram hJ s h z cache.value a g K).map fun stored => (cache, stored)

/-! ### Counts -/

theorem dirApproxFineSlotProgram_exactCalls (previous : FineStored J ι) (g : E × E)
    (j : Fin (J - 1)) : ExactCalls 1 (dirApproxFineSlotProgram hJ s h z m a previous g j) :=
  (approxEstimateProgram_exactCalls .fine _ _ _ _ _).map _

theorem dirApproxFineRoundProgram_exactCalls (previous : FineStored J ι) (g : Fin (J - 1) → E × E) :
    ExactCalls (J - 1) (dirApproxFineRoundProgram hJ s h z m a previous g) := by
  have ht := exactCalls_sequence (J - 1) 1
    (fun j => dirApproxFineSlotProgram hJ s h z m a previous (g j) j)
    (fun j => dirApproxFineSlotProgram_exactCalls hJ s h z m a previous (g j) j)
  simpa [dirApproxFineRoundProgram] using ht.map (fun values => some (fillFineNodes values))

theorem dirApproxFineIterationsProgram_exactCalls (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) :
    ExactCalls (K * (J - 1)) (dirApproxFineIterationsProgram hJ s h z m a g K) := by
  induction K with
  | zero => simpa [dirApproxFineIterationsProgram] using (ExactCalls.done (none : FineStored J ι))
  | succ K ih =>
    simpa [dirApproxFineIterationsProgram, Nat.add_mul] using
      ih.bind _ (fun previous => dirApproxFineRoundProgram_exactCalls hJ s h z m a previous (g K))

/-- **Exact evaluation count of the fine step**: `1 + K_Pic (J - 1)`, with `J - 1` fresh nodes per round
(the starting node reuses the cache) and no test. -/
theorem dirApproxFineProgram_exactCalls (gc : E × E) (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) :
    ExactCalls (1 + K * (J - 1)) (dirApproxFineProgram hJ s h z a gc g K) := by
  have h1 := (approxEstimateProgram_exactCalls .fine s a z gc.1 gc.2).bind
    (fun cache => (dirApproxFineIterationsProgram hJ s h z cache.value a g K).map
      fun stored => (cache, stored))
    (fun cache => (dirApproxFineIterationsProgram_exactCalls hJ s h z cache.value a g K).map _)
  simpa [approxBranchCount, dirApproxFineProgram] using h1

/-! ### Interpreted semantics -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Centered value of the estimate at node `j`: the interpreted result of the slot. -/
def dirApproxFineSlotValue (previous : FineStored J ι) (g : E × E) (j : Fin (J - 1)) : E :=
  (Oracle.runEstimate .fine (Oracle.normalizedField score) (fineNode hJ s h j) a
      (fineStoredEval hJ s h z m previous (fineNode hJ s h j)) g.1 g.2).value -
    Real.exp (fineNode hJ s h j - s) • m

/-- The raw events of the slot (one evaluation). -/
def dirApproxFineSlotEvents (previous : FineStored J ι) (g : E × E) (j : Fin (J - 1)) :
    List (ScoreEvent ι) :=
  (Oracle.runEstimate .fine (Oracle.normalizedField score) (fineNode hJ s h j) a
      (fineStoredEval hJ s h z m previous (fineNode hJ s h j)) g.1 g.2).evaluations.map
    (scoreEvent score)

def dirApproxFineRoundValues (previous : FineStored J ι) (g : Fin (J - 1) → E × E) :
    Fin (J - 1) → E :=
  fun j => dirApproxFineSlotValue hJ s h z m a score previous (g j) j

def dirApproxFineRoundEvents (previous : FineStored J ι) (g : Fin (J - 1) → E × E) :
    List (ScoreEvent ι) :=
  (List.ofFn fun j : Fin (J - 1) => dirApproxFineSlotEvents hJ s h z m a score previous (g j) j).flatten

/-- The stored curve after `K` rounds, by recursion on the completed previous round (pure
denotation, not an extra oracle call). -/
def dirApproxFineStoredRecurrence (g : ℕ → Fin (J - 1) → E × E) : ℕ → FineStored J ι
  | 0 => none
  | K + 1 => some (fillFineNodes
      (dirApproxFineRoundValues hJ s h z m a score (dirApproxFineStoredRecurrence g K) (g K)))

/-- The iterate `Z^{[K]}` at a real time. -/
def dirApproxFineCurve (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) (u : ℝ) : E :=
  fineStoredEval hJ s h z m (dirApproxFineStoredRecurrence hJ s h z m a score g K) u

/-- The cache computed at the starting point. -/
def dirApproxFineCacheRun (gc : E × E) : Oracle.EstimateRun (ι := ι) :=
  Oracle.runEstimate .fine (Oracle.normalizedField score) s a z gc.1 gc.2

theorem run_dirApproxFineSlotProgram (previous : FineStored J ι) (g : E × E) (j : Fin (J - 1)) :
    run score (dirApproxFineSlotProgram hJ s h z m a previous g j) =
      (dirApproxFineSlotValue hJ s h z m a score previous g j,
        dirApproxFineSlotEvents hJ s h z m a score previous g j) := by
  simp only [dirApproxFineSlotProgram, run_map, run_approxEstimateProgram]
  rfl

theorem run_dirApproxFineRoundProgram (previous : FineStored J ι) (g : Fin (J - 1) → E × E) :
    run score (dirApproxFineRoundProgram hJ s h z m a previous g) =
      (some (fillFineNodes (dirApproxFineRoundValues hJ s h z m a score previous g)),
        dirApproxFineRoundEvents hJ s h z m a score previous g) := by
  simp only [dirApproxFineRoundProgram, run_map, run_sequence, run_dirApproxFineSlotProgram]
  rfl

theorem run_dirApproxFineIterationsProgram (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) :
    run score (dirApproxFineIterationsProgram hJ s h z m a g K) =
      (dirApproxFineStoredRecurrence hJ s h z m a score g K,
        (List.ofFn fun k : Fin K => dirApproxFineRoundEvents hJ s h z m a score
          (dirApproxFineStoredRecurrence hJ s h z m a score g k) (g k)).flatten) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [dirApproxFineIterationsProgram, run_bind, ih, run_dirApproxFineRoundProgram,
      dirApproxFineStoredRecurrence]
    rw [List.ofFn_succ_last]
    simp

/-- **Interpreted fine step.**  The result is the cache run (`Oracle.runEstimate` at `(s, z)`) and the stored
curve after `K` rounds with that cache; the raw trace is the cache event followed by the rounds. -/
theorem run_dirApproxFineProgram (gc : E × E) (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) :
    run score (dirApproxFineProgram hJ s h z a gc g K) =
      ((dirApproxFineCacheRun s z a score gc,
        dirApproxFineStoredRecurrence hJ s h z (dirApproxFineCacheRun s z a score gc).value a
          score g K),
       (dirApproxFineCacheRun s z a score gc).evaluations.map (scoreEvent score) ++
        (List.ofFn fun k : Fin K => dirApproxFineRoundEvents hJ s h z
          (dirApproxFineCacheRun s z a score gc).value a score
          (dirApproxFineStoredRecurrence hJ s h z (dirApproxFineCacheRun s z a score gc).value
            a score g k) (g k)).flatten) := by
  unfold dirApproxFineProgram
  rw [run_bind, run_approxEstimateProgram]
  simp only [run_map, run_dirApproxFineIterationsProgram]
  rfl

theorem dirApproxFineProgram_run_length (gc : E × E) (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) :
    (run score (dirApproxFineProgram hJ s h z a gc g K)).2.length = 1 + K * (J - 1) :=
  (dirApproxFineProgram_exactCalls hJ s h z a gc g K).run_length score

theorem dirApproxFineProgram_cache (gc : E × E) (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) :
    (run score (dirApproxFineProgram hJ s h z a gc g K)).1.1.value =
      Oracle.anchorEstimate (Oracle.normalizedField score) s a z gc.1 := by
  rw [run_dirApproxFineProgram]
  rfl

/-- Every raw answer in the trace is the actual physical score at its recorded query. -/
theorem run_dirApproxFineProgram_answers (gc : E × E) (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) :
    ∀ e ∈ (run score (dirApproxFineProgram hJ s h z a gc g K)).2,
      e.2 = score e.1.variance e.1.physicalPoint := run_answers score _

/-! ### The stored curve is the per-round direct recurrence -/

/-- The estimate field of round `k`: at a fresh node time `u` the estimate at `(u, x)` with the Gaussian pair
of round `k` stored for that node; at every other time, in particular at the starting node `u = s`, the
cache `m` (so that the centered starting sample is `m - e^0 m = 0`). -/
def dirApproxFineRowField (g : ℕ → Fin (J - 1) → E × E) (k : ℕ) (u : ℝ) (x : E) : E :=
  if hu : ∃ j : Fin (J - 1), fineNode hJ s h j = u then
    (Oracle.runEstimate .fine (Oracle.normalizedField score) u a x
      (g k (Classical.choose hu)).1 (g k (Classical.choose hu)).2).value
  else m

theorem dirApproxFineNode_injective (hh : 0 < h) : Function.Injective (fineNode hJ s h : Fin (J - 1) → ℝ) := by
  intro j j' hj
  have := lobattoNode_injective hJ s (s + h) (by linarith) hj
  exact Fin.ext (by simpa [fineFreshIndex] using congrArg Fin.val this)

theorem dirApproxFineNode_ne_start (hh : 0 < h) (j : Fin (J - 1)) : fineNode hJ s h j ≠ s := by
  intro hj
  have h0 : lobattoNode J hJ s (s + h) ⟨0, by omega⟩ = s := lobattoNode_first hJ s (s + h)
  have := lobattoNode_injective hJ s (s + h) (by linarith) (hj.trans h0.symm)
  simp [fineFreshIndex] at this

theorem dirApproxFineRowField_node (hh : 0 < h) (g : ℕ → Fin (J - 1) → E × E) (k : ℕ)
    (j : Fin (J - 1)) (x : E) :
    dirApproxFineRowField hJ s h m a score g k (fineNode hJ s h j) x =
      (Oracle.runEstimate .fine (Oracle.normalizedField score) (fineNode hJ s h j) a x
        (g k j).1 (g k j).2).value := by
  have hex : ∃ j' : Fin (J - 1), fineNode hJ s h j' = fineNode hJ s h j := ⟨j, rfl⟩
  simp only [dirApproxFineRowField, hex, ↓reduceDIte]
  rw [dirApproxFineNode_injective hJ s h hh (Classical.choose_spec hex)]

theorem dirApproxFineRowField_start (hh : 0 < h) (g : ℕ → Fin (J - 1) → E × E) (k : ℕ) (x : E) :
    dirApproxFineRowField hJ s h m a score g k s x = m := by
  have hex : ¬ ∃ j : Fin (J - 1), fineNode hJ s h j = s := fun ⟨j, hj⟩ => dirApproxFineNode_ne_start hJ s h hh j hj
  simp only [dirApproxFineRowField, hex, ↓reduceDIte]

/-- The nodal data of a realized round are the centered samples of the round field along the previous
stored curve, including the cached zero at the starting node. -/
theorem dirApproxFine_round_samples (hh : 0 < h) (g : ℕ → Fin (J - 1) → E × E) (k : ℕ)
    (previous : FineStored J ι) :
    fillFineNodes (dirApproxFineRoundValues hJ s h z m a score previous (g k)) =
      directFineSamples hJ s h m (dirApproxFineRowField hJ s h m a score g k)
        (fineStoredEval hJ s h z m previous) := by
  have hz : directFineSamples hJ s h m (dirApproxFineRowField hJ s h m a score g k)
      (fineStoredEval hJ s h z m previous) ⟨0, by omega⟩ = 0 := by
    simp [directFineSamples, lobattoNode_first, directCenteredField,
      dirApproxFineRowField_start hJ s h m a score hh g k]
  rw [← fillFineNodes_eq hJ _ hz]
  congr 1
  funext j
  simp only [directFineSamples, directCenteredField, fineFreshIndex, dirApproxFineRoundValues,
    dirApproxFineSlotValue]
  change _ = dirApproxFineRowField hJ s h m a score g k (fineNode hJ s h j)
      (fineStoredEval hJ s h z m previous (fineNode hJ s h j)) -
    Real.exp (fineNode hJ s h j - s) • m
  rw [dirApproxFineRowField_node hJ s h m a score hh g k j]

/-- **Headline semantics (fine).**  The curve stored by the program is the per-round direct recurrence
`dirApproxFineRowsCurve` of `Predictor.directFineUpdate`, round `k` using its own realized field.  No single
field is assumed. -/
theorem dirApproxFineCurve_eq_rows (hh : 0 < h) (g : ℕ → Fin (J - 1) → E × E) (K : ℕ) :
    dirApproxFineCurve hJ s h z m a score g K =
      dirApproxFineRowsCurve hJ s h z m (dirApproxFineRowField hJ s h m a score g) K := by
  induction K with
  | zero => funext u; simp [dirApproxFineCurve, dirApproxFineStoredRecurrence, dirApproxFineRowsCurve]
  | succ K ih =>
    funext u
    have hd := dirApproxFine_round_samples hJ s h z m a score hh g K
      (dirApproxFineStoredRecurrence hJ s h z m a score g K)
    simp only [dirApproxFineCurve, dirApproxFineStoredRecurrence, fineStoredEval,
      dirApproxFineRowsCurve_succ, directFineUpdate, hd]
    have : fineStoredEval hJ s h z m (dirApproxFineStoredRecurrence hJ s h z m a score g K) =
        dirApproxFineRowsCurve hJ s h z m (dirApproxFineRowField hJ s h m a score g) K := by
      rw [← ih]; rfl
    rw [this]

/-- **Program-level semantics (fine).**  The stored curve returned by the program is the per-round direct
recurrence with the cache actually computed at `(s, z)` (the anchor estimate), unconditionally for `0 < h`;
the program makes exactly `1 + K (J - 1)` score evaluations. -/
theorem dirApproxFineProgram_semantics (hh : 0 < h) (gc : E × E) (g : ℕ → Fin (J - 1) → E × E)
    (K : ℕ) :
    ExactCalls (1 + K * (J - 1)) (dirApproxFineProgram hJ s h z a gc g K) ∧
      (run score (dirApproxFineProgram hJ s h z a gc g K)).2.length = 1 + K * (J - 1) ∧
      (run score (dirApproxFineProgram hJ s h z a gc g K)).1.1 = dirApproxFineCacheRun s z a score gc ∧
      ∀ u, fineStoredEval hJ s h z (run score (dirApproxFineProgram hJ s h z a gc g K)).1.1.value
          (run score (dirApproxFineProgram hJ s h z a gc g K)).1.2 u =
        dirApproxFineRowsCurve hJ s h z (dirApproxFineCacheRun s z a score gc).value
          (dirApproxFineRowField hJ s h (dirApproxFineCacheRun s z a score gc).value a score g) K u := by
  refine ⟨dirApproxFineProgram_exactCalls hJ s h z a gc g K,
    dirApproxFineProgram_run_length hJ s h z a score gc g K, ?_, ?_⟩
  · rw [run_dirApproxFineProgram]
  · intro u
    rw [run_dirApproxFineProgram]
    exact congrFun (dirApproxFineCurve_eq_rows hJ s h z _ a score hh g K) u

/-! ### Unread draws -/

/-- The fine estimate ignores the second Gaussian of each pair. -/
theorem dirApproxFineSlotProgram_congr (previous : FineStored J ι) (g g' : E × E) (hg : g.1 = g'.1)
    (j : Fin (J - 1)) :
    dirApproxFineSlotProgram hJ s h z m a previous g j =
      dirApproxFineSlotProgram hJ s h z m a previous g' j := by
  unfold dirApproxFineSlotProgram
  rw [hg]
  rfl

theorem dirApproxFineProgram_ignores_second_draws (gc gc' : E × E) (g g' : ℕ → Fin (J - 1) → E × E)
    (K : ℕ) (hgc : gc.1 = gc'.1) (hg : ∀ k j, (g k j).1 = (g' k j).1) :
    dirApproxFineProgram hJ s h z a gc g K = dirApproxFineProgram hJ s h z a gc' g' K := by
  unfold dirApproxFineProgram
  have hc : approxEstimateProgram .fine s a z gc.1 gc.2 =
      approxEstimateProgram .fine s a z gc'.1 gc'.2 := by
    rw [hgc]
    rfl
  rw [hc]
  congr 1
  funext cache
  congr 1
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [dirApproxFineIterationsProgram]
    rw [ih]
    congr 1
    funext previous
    unfold dirApproxFineRoundProgram
    congr 3
    funext j
    exact dirApproxFineSlotProgram_congr hJ s h z _ a previous _ _ (hg K j) j

/-- Rounds `k ≥ K` are never read. -/
theorem dirApproxFineIterationsProgram_ignores_unused (g g' : ℕ → Fin (J - 1) → E × E) (K : ℕ)
    (hk : ∀ k < K, g k = g' k) :
    dirApproxFineIterationsProgram hJ s h z m a g K = dirApproxFineIterationsProgram hJ s h z m a g' K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [dirApproxFineIterationsProgram]
    rw [ih (fun k hk' => hk k (by omega)), hk K (by omega)]

end SqrtDiffusion.Algorithm.Execution
