import SqrtDiffusion.Algorithm.Execution.ApproxEstimateProgram

/-! # Estimates at the distinct nodal points of a panel grid (shared endpoints evaluated once)

Generic, algorithm-independent building block for the coarse direct mesh of the latest `main_upper_v2`.
The coarse update `eq:approximate-picard-update` and residual validation work on `J` dyadic panels
with `n` Chebyshev--Lobatto nodes each.  Consecutive panels share an endpoint: the first node of panel
`i ≥ 1` is the last node of panel `i - 1`.  A shared endpoint is one nominal point; its estimate is
computed once (the slot `(i, 0)`, `i ≥ 1`, takes the value of the slot `(i - 1, n - 1)`), so a grid costs
`c (J (n - 1) + 1)` score evaluations (`c = 1` fine, `c = 2` coarse branch), not `c J n`.  This matches the
validation statement ("compare both one-sided derivatives with the same posterior mean estimate").

* `dirApproxOwner`, `dirApproxSlotCount`, `dirApproxSlotCount_sum`;
* `dirApproxGridProgram`: the `Fin J × Fin n` array of estimates at given nominal times and points, one
  `approxEstimateProgram` per unshared slot with that slot's Gaussian pair; its interpreted result is the
  array of `Oracle.runEstimate` values (`run_dirApproxGridProgram`) and it makes exactly
  `c (J (n - 1) + 1)` evaluations (`dirApproxGridProgram_exactCalls`).
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### Shared endpoints -/

/-- The slot `(i, 0)` with `i > 0` is the right endpoint `(i - 1, n - 1)` of the previous panel; every other
slot is its own owner. -/
def dirApproxOwner {J n : ℕ} (i : Fin J) (j : Fin n) : Fin J × Fin n :=
  if i.val ≠ 0 ∧ j.val = 0 then
    (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩)
  else (i, j)

/-- Number of score evaluations of a slot: zero at a shared endpoint, `c` otherwise. -/
def dirApproxSlotCount {J n : ℕ} (branch : Oracle.EstimateBranch) (i : Fin J) (j : Fin n) : ℕ :=
  if i.val ≠ 0 ∧ j.val = 0 then 0 else approxBranchCount branch

theorem dirApproxOwner_of_unshared {J n : ℕ} (i : Fin J) (j : Fin n)
    (hs : ¬ (i.val ≠ 0 ∧ j.val = 0)) : dirApproxOwner i j = (i, j) := by
  simp only [dirApproxOwner, hs, ↓reduceIte]

theorem dirApproxOwner_of_shared {J n : ℕ} (i : Fin J) (j : Fin n) (hs : i.val ≠ 0 ∧ j.val = 0) :
    dirApproxOwner i j =
      (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, ⟨n - 1, Nat.sub_lt j.pos Nat.one_pos⟩) := by
  have hc : (i.val ≠ 0 ∧ j.val = 0) = True := eq_true hs
  simp only [dirApproxOwner, hc, ↓reduceIte]

/-- The owner of a slot is never itself a shared endpoint (at least two nodes per panel). -/
theorem dirApproxOwner_unshared {J n : ℕ} (hn : 2 ≤ n) (i : Fin J) (j : Fin n) :
    ¬ ((dirApproxOwner i j).1.val ≠ 0 ∧ (dirApproxOwner i j).2.val = 0) := by
  by_cases hs : i.val ≠ 0 ∧ j.val = 0
  · rw [dirApproxOwner_of_shared i j hs]
    simp only [ne_eq, not_and]
    intro _
    omega
  · rw [dirApproxOwner_of_unshared i j hs]
    exact hs

theorem dirApproxOwner_idem {J n : ℕ} (hn : 2 ≤ n) (i : Fin J) (j : Fin n) :
    dirApproxOwner (dirApproxOwner i j).1 (dirApproxOwner i j).2 = dirApproxOwner i j :=
  dirApproxOwner_of_unshared _ _ (dirApproxOwner_unshared hn i j)

/-- A grid with `J` panels of `n` nodes costs `c (J (n - 1) + 1)` evaluations. -/
theorem dirApproxSlotCount_sum {J n : ℕ} (branch : Oracle.EstimateBranch) (hJ : 0 < J) (hn : 0 < n) :
    ∑ i : Fin J, ∑ j : Fin n, dirApproxSlotCount branch i j =
      approxBranchCount branch * (J * (n - 1) + 1) := by
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hrow0 (i : Fin (J' + 1)) (hi : i.val = 0) :
      ∑ j : Fin (n' + 1), dirApproxSlotCount branch i j = approxBranchCount branch * (n' + 1) := by
    have : ∀ j : Fin (n' + 1), dirApproxSlotCount branch i j = approxBranchCount branch := by
      intro j
      simp [dirApproxSlotCount, hi]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hrow1 (i : Fin (J' + 1)) (hi : i.val ≠ 0) :
      ∑ j : Fin (n' + 1), dirApproxSlotCount branch i j = approxBranchCount branch * n' := by
    rw [Fin.sum_univ_succ]
    have h0 : dirApproxSlotCount (J := J' + 1) (n := n' + 1) branch i 0 = 0 := by
      simp [dirApproxSlotCount, hi]
    have h1 : ∀ j : Fin n', dirApproxSlotCount (J := J' + 1) (n := n' + 1) branch i j.succ =
        approxBranchCount branch := by
      intro j
      simp [dirApproxSlotCount]
    simp only [h0, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add]
    ring
  rw [Fin.sum_univ_succ, hrow0 0 rfl]
  have : ∀ i : Fin J', ∑ j : Fin (n' + 1), dirApproxSlotCount branch i.succ j =
      approxBranchCount branch * n' := fun i => hrow1 i.succ (by simp)
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.add_sub_cancel]
  ring

/-! ### The grid program -/

variable {J n : ℕ} (branch : Oracle.EstimateBranch) (a : ℝ)
  (node : Fin J → Fin n → ℝ) (pt : Fin J → Fin n → EuclideanSpace ℝ ι)

/-- The estimate at one slot; a shared endpoint is not evaluated again (placeholder `0`, overwritten in
`dirApproxFill`). -/
def dirApproxGridSlotProgram (g : E × E) (i : Fin J) (j : Fin n) : ScoreProgram ι E :=
  if i.val ≠ 0 ∧ j.val = 0 then .done 0 else
    (approxEstimateProgram branch (node i j) a (pt i j) g.1 g.2).map
      fun r : Oracle.EstimateRun (ι := ι) => r.value

/-- A shared endpoint takes the value of the last node of the previous panel. -/
def dirApproxFill (raw : Fin J → Fin n → E) : Fin J → Fin n → E :=
  fun i j => raw (dirApproxOwner i j).1 (dirApproxOwner i j).2

/-- The estimates at all distinct nominal points `(node i j, pt i j)` of the grid, with the Gaussian pair
`g i j` of each unshared slot, read panel by panel and node by node. -/
def dirApproxGridProgram (g : Fin J → Fin n → E × E) : ScoreProgram ι (Fin J → Fin n → E) :=
  (ScoreProgram.sequence J fun i => ScoreProgram.sequence n fun j =>
      dirApproxGridSlotProgram branch a node pt (g i j) i j).map dirApproxFill

theorem dirApproxGridSlotProgram_exactCalls (g : E × E) (i : Fin J) (j : Fin n) :
    ExactCalls (dirApproxSlotCount branch i j) (dirApproxGridSlotProgram branch a node pt g i j) := by
  unfold dirApproxGridSlotProgram dirApproxSlotCount
  split_ifs
  · exact ExactCalls.done _
  · exact (approxEstimateProgram_exactCalls _ _ _ _ _ _).map _

/-- **Exact evaluation count of a grid**: `c (J (n - 1) + 1)`. -/
theorem dirApproxGridProgram_exactCalls (hJ : 0 < J) (hn : 0 < n) (g : Fin J → Fin n → E × E) :
    ExactCalls (approxBranchCount branch * (J * (n - 1) + 1))
      (dirApproxGridProgram branch a node pt g) := by
  have hin (i : Fin J) := approxExactCalls_sequenceSum (ι := ι) n
    (fun j => dirApproxSlotCount branch i j)
    (fun j => dirApproxGridSlotProgram branch a node pt (g i j) i j)
    (fun j => dirApproxGridSlotProgram_exactCalls branch a node pt (g i j) i j)
  have hout := approxExactCalls_sequenceSum (ι := ι) J
    (fun i => ∑ j : Fin n, dirApproxSlotCount branch i j)
    (fun i => ScoreProgram.sequence n fun j => dirApproxGridSlotProgram branch a node pt (g i j) i j)
    hin
  rw [dirApproxSlotCount_sum branch hJ hn] at hout
  exact hout.map _

/-! ### Interpreted grid -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The estimate value at a slot (proof denotation of the interpreted result). -/
def dirApproxGridValue (g : E × E) (i : Fin J) (j : Fin n) : E :=
  (Oracle.runEstimate branch (Oracle.normalizedField score) (node i j) a (pt i j) g.1 g.2).value

/-- The raw events of a slot: none at a shared endpoint. -/
def dirApproxGridSlotEvents (g : E × E) (i : Fin J) (j : Fin n) : List (ScoreEvent ι) :=
  if i.val ≠ 0 ∧ j.val = 0 then [] else
    (Oracle.runEstimate branch (Oracle.normalizedField score) (node i j) a (pt i j) g.1 g.2).evaluations.map
      (scoreEvent score)

/-- The array of estimates: every slot reads the value of its owner. -/
def dirApproxGridValues (g : Fin J → Fin n → E × E) : Fin J → Fin n → E :=
  fun i j => dirApproxGridValue branch a node pt score
    (g (dirApproxOwner i j).1 (dirApproxOwner i j).2) (dirApproxOwner i j).1 (dirApproxOwner i j).2

/-- The raw events of a grid: panels in order, nodes in order within a panel. -/
def dirApproxGridEvents (g : Fin J → Fin n → E × E) : List (ScoreEvent ι) :=
  (List.ofFn fun i : Fin J => (List.ofFn fun j : Fin n =>
    dirApproxGridSlotEvents branch a node pt score (g i j) i j).flatten).flatten

theorem run_dirApproxGridSlotProgram (g : E × E) (i : Fin J) (j : Fin n) :
    run score (dirApproxGridSlotProgram branch a node pt g i j) =
      (if i.val ≠ 0 ∧ j.val = 0 then 0 else dirApproxGridValue branch a node pt score g i j,
       dirApproxGridSlotEvents branch a node pt score g i j) := by
  unfold dirApproxGridSlotProgram dirApproxGridSlotEvents dirApproxGridValue
  split_ifs with h
  · rfl
  · simp only [run_map, run_approxEstimateProgram]

theorem run_dirApproxGridProgram (hn : 2 ≤ n) (g : Fin J → Fin n → E × E) :
    run score (dirApproxGridProgram branch a node pt g) =
      (dirApproxGridValues branch a node pt score g, dirApproxGridEvents branch a node pt score g) := by
  unfold dirApproxGridProgram dirApproxGridEvents
  rw [run_map, run_sequence]
  simp only [run_sequence, run_dirApproxGridSlotProgram]
  refine Prod.ext ?_ rfl
  dsimp only
  funext i j
  have hu := dirApproxOwner_unshared hn i j
  simp only [dirApproxFill, dirApproxGridValues, hu, ↓reduceIte]

theorem dirApproxGridValues_apply (g : Fin J → Fin n → E × E) (i : Fin J) (j : Fin n)
    (hs : ¬ (i.val ≠ 0 ∧ j.val = 0)) :
    dirApproxGridValues branch a node pt score g i j =
      dirApproxGridValue branch a node pt score (g i j) i j := by
  unfold dirApproxGridValues
  rw [dirApproxOwner_of_unshared i j hs]

theorem dirApproxGridEvents_length (hJ : 0 < J) (hn : 2 ≤ n) (g : Fin J → Fin n → E × E) :
    (dirApproxGridEvents branch a node pt score g).length =
      approxBranchCount branch * (J * (n - 1) + 1) := by
  have := (dirApproxGridProgram_exactCalls branch a node pt hJ (by omega) g).run_length score
  rwa [run_dirApproxGridProgram branch a node pt score hn] at this

end SqrtDiffusion.Algorithm.Execution
