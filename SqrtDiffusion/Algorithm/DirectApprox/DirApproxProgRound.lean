import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgGrid
import SqrtDiffusion.Algorithm.Execution.CoarseStoredCurve

/-! # Coarse Picard rounds on the direct dyadic mesh, and their per-round semantics

Latest `main_upper_v2`, `eq:approximate-picard-update`.  On a coarse interval `[s, s + h]` the update keeps
`Z^{[k+1]} = Z^E` on the startup interval `[s, s + τ₀]`, `τ₀ = h 2^{-J}`, and on the `J` dyadic panels
(`Predictor.directCoarseEndpoint`) adds the exact integral of the interpolant of the centered nodal data
`f^{[k]}(u_{ι,j}) = m̂^est(Z^{[k]}_{u_{ι,j}}) - e^{u_{ι,j} - s} m̂_s^cache` at the `J` Chebyshev--Lobatto
nodes of each panel (`Execution.coarseNode`).  A shared panel endpoint is one nominal point and is
evaluated once (`DirApproxProgGrid.lean`); the first node `u = s + τ₀` of panel `0` (where the correction
vanishes) has the same nominal point `(s + τ₀, Z^E(s + τ₀))` in every round and is evaluated in every round
with fresh draws.  A round therefore costs `2 (J (J - 1) + 1)` evaluations (coarse estimates).

* `dirApproxRoundDataProgram`, `dirApproxRoundProgram`, `dirApproxIterationsProgram`: the physical
  instructions; the stored curve is `Execution.coarseStoredEval` (Euler curve plus
  `directCoarseNodalIntegral` of the stored data).
* `dirApproxRowsCurve`: the semantic target, the **per-round direct recurrence**
  `Z^{[k+1]} = directCoarseUpdate (F k) Z^{[k]}` with round-dependent fields;
  `dirApproxCoarseCurve_eq_rows` proves that the stored curve equals it, for `0 < h`, with the field
  `dirApproxRowField` of the realized estimates of round `k`.  No single field is assumed (a single field
  cannot realize the program for `K_Pic ≥ 2`, because the nominal point at the first node is the same in
  every round while the estimates differ).
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### The per-round semantic target (generic normed space) -/

section Rows
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : ℕ}

/-- **Per-round direct coarse recurrence.**  `Z^{[0]} = Z^E` and
`Z^{[k+1]} = directCoarseUpdate (F k) Z^{[k]}`, where round `k` has its own nodal field `F k`. -/
def dirApproxRowsCurve (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (F : ℕ → ℝ → V → V) : ℕ → ℝ → V
  | 0 => directEulerCurve s z m
  | k + 1 => directCoarseUpdate hJ s h z m (F k) (dirApproxRowsCurve hJ s h z m F k)

theorem dirApproxRowsCurve_zero (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (F : ℕ → ℝ → V → V) :
    dirApproxRowsCurve hJ s h z m F 0 = directEulerCurve s z m := rfl

theorem dirApproxRowsCurve_succ (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (F : ℕ → ℝ → V → V) (k : ℕ) :
    dirApproxRowsCurve hJ s h z m F (k + 1) =
      directCoarseUpdate hJ s h z m (F k) (dirApproxRowsCurve hJ s h z m F k) := rfl

/-- A round-independent field recovers the existing deterministic recurrence. -/
theorem dirApproxRowsCurve_const (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (F : ℝ → V → V) (k : ℕ) :
    dirApproxRowsCurve hJ s h z m (fun _ => F) k = directCoarsePicard hJ s h z m F k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dirApproxRowsCurve_succ, directCoarsePicard, ih]

theorem continuous_dirApproxRowsCurve (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (F : ℕ → ℝ → V → V)
    (k : ℕ) : Continuous (dirApproxRowsCurve hJ s h z m F k) := by
  cases k with
  | zero => exact continuous_directEulerCurve _ _ _
  | succ k => exact continuous_directCoarseUpdate _ _ _ _ _ _ _

end Rows

/-! ### Programs -/

variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι) (a : ℝ)

/-- The nominal points `Z^{[k]}(u_{ι,j})` of a round: the previous stored curve at the panel nodes. -/
def dirApproxNodePoint (previous : CoarseStored J ι) : Fin J → Fin J → EuclideanSpace ℝ ι :=
  fun i j => coarseStoredEval hJ s h z m previous (coarseNode hJ s h i j)

/-- The centered nodal data of one Picard update: every distinct node is estimated once from the previous
stored curve (coarse branch), and the rescaled cache is subtracted. -/
def dirApproxRoundDataProgram (previous : CoarseStored J ι) (g : Fin J → Fin J → E × E) :
    ScoreProgram ι (CoarseArray J ι) :=
  (dirApproxGridProgram .coarse a (coarseNode hJ s h) (dirApproxNodePoint hJ s h z m previous) g).map
    fun est i j => est i j - Real.exp (coarseNode hJ s h i j - s) • m

/-- One Picard update, returning the new stored curve. -/
def dirApproxRoundProgram (previous : CoarseStored J ι) (g : Fin J → Fin J → E × E) :
    ScoreProgram ι (CoarseStored J ι) :=
  (dirApproxRoundDataProgram hJ s h z m a previous g).map some

/-- `K` rounds from the Euler curve, the latest round last; round `k` reads the array `g k` only. -/
def dirApproxIterationsProgram (g : ℕ → Fin J → Fin J → E × E) : ℕ → ScoreProgram ι (CoarseStored J ι)
  | 0 => .done none
  | K + 1 => (dirApproxIterationsProgram g K).bind
      (fun previous => dirApproxRoundProgram hJ s h z m a previous (g K))

/-! ### Counts -/

/-- The evaluations of one Picard round: `2 (J (J - 1) + 1)`. -/
def dirApproxRoundCount (J : ℕ) : ℕ := approxBranchCount .coarse * (J * (J - 1) + 1)

theorem dirApproxRoundCount_eq (J : ℕ) : dirApproxRoundCount J = 2 * (J * (J - 1) + 1) := rfl

theorem dirApproxRoundDataProgram_exactCalls (previous : CoarseStored J ι) (g : Fin J → Fin J → E × E) :
    ExactCalls (dirApproxRoundCount J) (dirApproxRoundDataProgram hJ s h z m a previous g) :=
  (dirApproxGridProgram_exactCalls .coarse a _ _ (by omega) (by omega) g).map _

theorem dirApproxRoundProgram_exactCalls (previous : CoarseStored J ι) (g : Fin J → Fin J → E × E) :
    ExactCalls (dirApproxRoundCount J) (dirApproxRoundProgram hJ s h z m a previous g) :=
  (dirApproxRoundDataProgram_exactCalls hJ s h z m a previous g).map _

theorem dirApproxIterationsProgram_exactCalls (g : ℕ → Fin J → Fin J → E × E) (K : ℕ) :
    ExactCalls (K * dirApproxRoundCount J) (dirApproxIterationsProgram hJ s h z m a g K) := by
  induction K with
  | zero => simpa [dirApproxIterationsProgram] using (ExactCalls.done (none : CoarseStored J ι))
  | succ K ih =>
    simpa [dirApproxIterationsProgram, Nat.add_mul] using
      ih.bind _ (fun previous => dirApproxRoundProgram_exactCalls hJ s h z m a previous (g K))

/-! ### Interpreted rounds -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The nodal data of the interpreted round. -/
def dirApproxRoundData (previous : CoarseStored J ι) (g : Fin J → Fin J → E × E) : CoarseArray J ι :=
  fun i j => dirApproxGridValues .coarse a (coarseNode hJ s h) (dirApproxNodePoint hJ s h z m previous)
    score g i j - Real.exp (coarseNode hJ s h i j - s) • m

/-- The raw events of the interpreted round. -/
def dirApproxRoundEvents (previous : CoarseStored J ι) (g : Fin J → Fin J → E × E) :
    List (ScoreEvent ι) :=
  dirApproxGridEvents .coarse a (coarseNode hJ s h) (dirApproxNodePoint hJ s h z m previous) score g

/-- The stored curve after `K` rounds, by recursion on the completed previous round (pure denotation). -/
def dirApproxCoarseStoredRecurrence (g : ℕ → Fin J → Fin J → E × E) : ℕ → CoarseStored J ι
  | 0 => none
  | K + 1 => some (dirApproxRoundData hJ s h z m a score (dirApproxCoarseStoredRecurrence g K) (g K))

/-- The iterate `Z^{[K]}` at a real time. -/
def dirApproxCoarseCurve (g : ℕ → Fin J → Fin J → E × E) (K : ℕ) (u : ℝ) : E :=
  coarseStoredEval hJ s h z m (dirApproxCoarseStoredRecurrence hJ s h z m a score g K) u

theorem run_dirApproxRoundDataProgram (previous : CoarseStored J ι) (g : Fin J → Fin J → E × E) :
    run score (dirApproxRoundDataProgram hJ s h z m a previous g) =
      (dirApproxRoundData hJ s h z m a score previous g,
        dirApproxRoundEvents hJ s h z m a score previous g) := by
  unfold dirApproxRoundDataProgram dirApproxRoundData dirApproxRoundEvents
  rw [run_map, run_dirApproxGridProgram .coarse a _ _ score (by omega) g]

theorem run_dirApproxRoundProgram (previous : CoarseStored J ι) (g : Fin J → Fin J → E × E) :
    run score (dirApproxRoundProgram hJ s h z m a previous g) =
      (some (dirApproxRoundData hJ s h z m a score previous g),
        dirApproxRoundEvents hJ s h z m a score previous g) := by
  unfold dirApproxRoundProgram
  rw [run_map, run_dirApproxRoundDataProgram]

theorem run_dirApproxIterationsProgram (g : ℕ → Fin J → Fin J → E × E) (K : ℕ) :
    run score (dirApproxIterationsProgram hJ s h z m a g K) =
      (dirApproxCoarseStoredRecurrence hJ s h z m a score g K,
        (List.ofFn fun k : Fin K => dirApproxRoundEvents hJ s h z m a score
          (dirApproxCoarseStoredRecurrence hJ s h z m a score g k) (g k)).flatten) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [dirApproxIterationsProgram, run_bind, ih, run_dirApproxRoundProgram,
      dirApproxCoarseStoredRecurrence]
    rw [List.ofFn_succ_last]
    simp

theorem dirApproxRoundEvents_length (previous : CoarseStored J ι) (g : Fin J → Fin J → E × E) :
    (dirApproxRoundEvents hJ s h z m a score previous g).length = dirApproxRoundCount J :=
  dirApproxGridEvents_length .coarse a _ _ score (by omega) (by omega) g

theorem dirApproxIterationsProgram_run_length (g : ℕ → Fin J → Fin J → E × E) (K : ℕ) :
    (run score (dirApproxIterationsProgram hJ s h z m a g K)).2.length = K * dirApproxRoundCount J :=
  (dirApproxIterationsProgram_exactCalls hJ s h z m a g K).run_length score

/-- Rounds `k ≥ K` are never read. -/
theorem dirApproxIterationsProgram_ignores_unused (g g' : ℕ → Fin J → Fin J → E × E) (K : ℕ)
    (hk : ∀ k < K, g k = g' k) :
    dirApproxIterationsProgram hJ s h z m a g K = dirApproxIterationsProgram hJ s h z m a g' K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [dirApproxIterationsProgram]
    rw [ih (fun k hk' => hk k (by omega)), hk K (by omega)]

/-! ### Distinct nodes of distinct unshared slots -/

theorem dirApproxOwner_node (i j : Fin J) :
    coarseNode hJ s h (dirApproxOwner i j).1 (dirApproxOwner i j).2 = coarseNode hJ s h i j := by
  by_cases hs : i.val ≠ 0 ∧ j.val = 0
  · rw [dirApproxOwner_of_shared i j hs]
    obtain ⟨hi, hj⟩ := hs
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    unfold coarseNode
    rw [hj0, lobattoNode_first, lobattoNode_last]
    exact directCoarsePanel_shared_endpoint J s h
      (i := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) (j := i) (by simp; omega)
  · rw [dirApproxOwner_of_unshared i j hs]

section Injectivity

variable {h} (hh : 0 < h)

include hh

theorem coarseNode_mem (i j : Fin J) :
    coarseNode hJ s h i j ∈ Set.Icc (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) :=
  lobattoNode_mem hJ _ _ (directCoarsePanel_width_pos J s hh i |> sub_pos.mp |>.le) j

theorem dirApproxOwner_eq_of_node_lt {i i' : Fin J} (hii : i < i') {j j' : Fin J}
    (hnode : coarseNode hJ s h i j = coarseNode hJ s h i' j') :
    dirApproxOwner i j = dirApproxOwner i' j' := by
  have hsucc : i.succ ≤ i'.castSucc := by
    rw [Fin.le_def]
    simpa using hii
  have hmono := (directCoarseEndpoint_strictMono J s hh).monotone
  have h1 := (coarseNode_mem hJ s hh i j).2
  have h2 := (coarseNode_mem hJ s hh i' j').1
  have h3 := hmono hsucc
  have hA : coarseNode hJ s h i j = directCoarseEndpoint J s h i.succ :=
    le_antisymm h1 (by linarith)
  have hB : coarseNode hJ s h i' j' = directCoarseEndpoint J s h i'.castSucc :=
    le_antisymm (by linarith) h2
  have hC : directCoarseEndpoint J s h i.succ = directCoarseEndpoint J s h i'.castSucc := by
    rw [← hA, ← hB, hnode]
  have hD : i.succ = i'.castSucc := (directCoarseEndpoint_strictMono J s hh).injective hC
  have hD' : i'.val = i.val + 1 := by
    have := congrArg Fin.val hD
    simpa using this.symm
  have hj : j = ⟨J - 1, by omega⟩ := by
    apply lobattoNode_injective hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh i))
    show coarseNode hJ s h i j = coarseNode hJ s h i ⟨J - 1, by omega⟩
    rw [hA]
    unfold coarseNode
    rw [lobattoNode_last]
  have hj' : j'.val = 0 := by
    have hj0 : j' = ⟨0, by omega⟩ := by
      apply lobattoNode_injective hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh i'))
      show coarseNode hJ s h i' j' = coarseNode hJ s h i' ⟨0, by omega⟩
      rw [hB]
      unfold coarseNode
      rw [lobattoNode_first]
    simp [hj0]
  have hi'0 : i'.val ≠ 0 := by omega
  have hnotshared : ¬ (i.val ≠ 0 ∧ j.val = 0) := by
    rw [hj]
    simp only [ne_eq, not_and]
    intro _
    omega
  rw [dirApproxOwner_of_unshared i j hnotshared, dirApproxOwner_of_shared i' j' ⟨hi'0, hj'⟩, hj]
  refine Prod.ext (Fin.ext ?_) rfl
  simp only
  omega

/-- Two slots with the same nominal time have the same owner: distinct panels can share only their common
endpoint, which is evaluated once. -/
theorem dirApproxOwner_eq_of_node_eq {i i' : Fin J} {j j' : Fin J}
    (hnode : coarseNode hJ s h i j = coarseNode hJ s h i' j') :
    dirApproxOwner i j = dirApproxOwner i' j' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact dirApproxOwner_eq_of_node_lt hJ s hh hlt hnode
  · subst heq
    have : j = j' :=
      lobattoNode_injective hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh i)) hnode
    rw [this]
  · exact (dirApproxOwner_eq_of_node_lt hJ s hh hgt hnode.symm).symm

end Injectivity

/-! ### The stored curve is the per-round direct recurrence -/

/-- The estimate field of round `k`: at a node time `u`, the estimate at the nominal point `(u, x)` with the
Gaussian pair of round `k` stored for that node (its owner's pair); `0` away from the nodes, where the
algorithm needs no estimate. -/
def dirApproxRowField (g : ℕ → Fin J → Fin J → E × E) (k : ℕ) (u : ℝ) (x : E) : E :=
  if hu : ∃ p : Fin J × Fin J, coarseNode hJ s h p.1 p.2 = u then
    (Oracle.runEstimate .coarse (Oracle.normalizedField score) u a x
      (g k (dirApproxOwner (Classical.choose hu).1 (Classical.choose hu).2).1
        (dirApproxOwner (Classical.choose hu).1 (Classical.choose hu).2).2).1
      (g k (dirApproxOwner (Classical.choose hu).1 (Classical.choose hu).2).1
        (dirApproxOwner (Classical.choose hu).1 (Classical.choose hu).2).2).2).value
  else 0

theorem dirApproxRowField_node (hh : 0 < h) (g : ℕ → Fin J → Fin J → E × E) (k : ℕ)
    (i j : Fin J) (x : E) :
    dirApproxRowField hJ s h a score g k (coarseNode hJ s h i j) x =
      (Oracle.runEstimate .coarse (Oracle.normalizedField score) (coarseNode hJ s h i j) a x
        (g k (dirApproxOwner i j).1 (dirApproxOwner i j).2).1
        (g k (dirApproxOwner i j).1 (dirApproxOwner i j).2).2).value := by
  have hex : ∃ p : Fin J × Fin J, coarseNode hJ s h p.1 p.2 = coarseNode hJ s h i j := ⟨(i, j), rfl⟩
  simp only [dirApproxRowField, hex, ↓reduceDIte]
  rw [dirApproxOwner_eq_of_node_eq hJ s hh (Classical.choose_spec hex)]

/-- The nodal data of the realized round are the centered samples of the round field along the previous
stored curve. -/
theorem dirApproxRoundData_eq_samples (hh : 0 < h) (g : ℕ → Fin J → Fin J → E × E) (k : ℕ)
    (previous : CoarseStored J ι) :
    dirApproxRoundData hJ s h z m a score previous (g k) =
      directCoarseSamples hJ s h m (dirApproxRowField hJ s h a score g k)
        (coarseStoredEval hJ s h z m previous) := by
  funext i j
  simp only [dirApproxRoundData, directCoarseSamples, directCenteredField, dirApproxGridValues,
    dirApproxGridValue, dirApproxNodePoint]
  change _ = dirApproxRowField hJ s h a score g k (coarseNode hJ s h i j)
      (coarseStoredEval hJ s h z m previous (coarseNode hJ s h i j)) -
    Real.exp (coarseNode hJ s h i j - s) • m
  rw [dirApproxRowField_node hJ s h a score hh g k i j]
  have hn := dirApproxOwner_node hJ s h i j
  simp only [hn]

/-- **Headline semantics (coarse).**  The curve stored after `K` rounds is the per-round direct recurrence
`dirApproxRowsCurve` of `Predictor.directCoarseUpdate`, round `k` using its own realized field.  No single
field is assumed. -/
theorem dirApproxCoarseCurve_eq_rows (hh : 0 < h) (g : ℕ → Fin J → Fin J → E × E) (K : ℕ) :
    dirApproxCoarseCurve hJ s h z m a score g K =
      dirApproxRowsCurve hJ s h z m (dirApproxRowField hJ s h a score g) K := by
  induction K with
  | zero => funext u; simp [dirApproxCoarseCurve, dirApproxCoarseStoredRecurrence, dirApproxRowsCurve]
  | succ K ih =>
    funext u
    have hd := dirApproxRoundData_eq_samples hJ s h z m a score hh g K
      (dirApproxCoarseStoredRecurrence hJ s h z m a score g K)
    simp only [dirApproxCoarseCurve, dirApproxCoarseStoredRecurrence, coarseStoredEval,
      dirApproxRowsCurve_succ, directCoarseUpdate, hd]
    have : coarseStoredEval hJ s h z m (dirApproxCoarseStoredRecurrence hJ s h z m a score g K) =
        dirApproxRowsCurve hJ s h z m (dirApproxRowField hJ s h a score g) K := by
      rw [← ih]; rfl
    rw [this]

theorem dirApproxCoarseCurve_zero (g : ℕ → Fin J → Fin J → E × E) :
    dirApproxCoarseCurve hJ s h z m a score g 0 = directEulerCurve s z m := by
  funext u; simp [dirApproxCoarseCurve, dirApproxCoarseStoredRecurrence]

end SqrtDiffusion.Algorithm.Execution
