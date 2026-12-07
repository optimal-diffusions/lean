import SqrtDiffusion.Algorithm.Execution.ApproxEstimateProgram
import SqrtDiffusion.Predictor.Retained.Picard

/-! # The retained Picard iteration with estimated nodal data, as physical instructions

Appendix `sec:approximate-predictor-construction` of the pinned manuscript,
`eq:approximate-picard-update`.  The program (i) computes the cached estimate
`m̂_s^cache = m̂^est(s,z)` through the actual `Oracle.runEstimate` branches (`approxEstimateProgram`),
(ii) performs `K` rounds; round `k` reads the whole previous stored curve `Z^{[k]}`, forms the
nominal point `(u_{ι,j}, Z^{[k]}(u_{ι,j}))` at each node of each interpolation subinterval, computes
one posterior mean estimate there with a fresh pair of Gaussians, and stores the centered nodal data
`f^{[k]}(u_{ι,j}) = m̂^est(Z^{[k]}_{u_{ι,j}}) - e^{u_{ι,j}-s} m̂_s^cache`.  The stored curve
`Z^{[k+1]} = Z^E + 𝒰 f^{[k]}` is the Euler curve plus the retained nested operator
(`Predictor.retainedCorrection`) applied to the stored data.

A shared endpoint `x_{ι+1}` is a node of two subintervals but a single nominal point: it is
evaluated once (the slot `(ι+1, 0)` reuses the stored value of the slot `(ι, J-1)`), as for the
validation nodes, where the same estimate is compared with both one-sided derivatives.  Hence a
round costs `c (M N + 1)` evaluations, with `c = 1` on fine and `c = 2` on coarse intervals, `M` the
number of subintervals and `N + 1 = J` the number of nodes.

The program has no score argument; `run score` is the interpreter.  No test, tolerance or
corrector occurs in this file.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Stored curves: the Euler tag, or the centered nodal data of the last completed round. -/
abbrev ApproxStored (N M : ℕ) (ι : Type u) := Option (Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)

variable {N M : ℕ} (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ)
  (z m : EuclideanSpace ℝ ι)

/-- The stored predictor curve `Z^{[k]}` at a real time: Euler curve plus the retained correction.
Reading it makes no score evaluation. -/
def approxStoredEval (stored : ApproxStored N M ι) (u : ℝ) : E :=
  directEulerCurve s z m u +
    match stored with
    | none => 0
    | some data => retainedCorrection hN s mesh data u

@[simp] theorem approxStoredEval_none (u : ℝ) :
    approxStoredEval hN s mesh z m (none : ApproxStored N M ι) u = directEulerCurve s z m u := by
  simp [approxStoredEval]

theorem approxStoredEval_some (data : Fin M → Fin (N + 1) → E) (u : ℝ) :
    approxStoredEval hN s mesh z m (some data) u =
      directEulerCurve s z m u + retainedCorrection hN s mesh data u := rfl

/-! ### Shared endpoints -/

/-- The slot `(ι, 0)` with `ι > 0` is the right endpoint of the previous subinterval. -/
def approxOwner (i : Fin M) (j : Fin (N + 1)) : Fin M × Fin (N + 1) :=
  if i.val ≠ 0 ∧ j.val = 0 then (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, Fin.last N)
  else (i, j)

/-- Number of score evaluations of a slot: zero at a shared endpoint, `c` otherwise. -/
def approxSlotCount (branch : Oracle.EstimateBranch) (i : Fin M) (j : Fin (N + 1)) : ℕ :=
  if i.val ≠ 0 ∧ j.val = 0 then 0 else approxBranchCount branch

theorem approxOwner_node (i : Fin M) (j : Fin (N + 1)) :
    retainedNode hN mesh (approxOwner i j).1 (approxOwner i j).2 = retainedNode hN mesh i j := by
  unfold approxOwner
  split_ifs with h
  · obtain ⟨hi, hj⟩ := h
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [hj0, retainedNode_first, retainedNode_last]
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  · rfl

include hN in
theorem approxOwner_unshared (i : Fin M) (j : Fin (N + 1)) :
    ¬ ((approxOwner i j).1.val ≠ 0 ∧ (approxOwner i j).2.val = 0) := by
  unfold approxOwner
  split_ifs with h
  · simp only [Fin.val_last]
    omega
  · exact h

include hN in
theorem approxOwner_idem (i : Fin M) (j : Fin (N + 1)) :
    approxOwner (approxOwner i j).1 (approxOwner i j).2 = approxOwner i j := by
  have h := approxOwner_unshared hN i j
  unfold approxOwner at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-! ### One nodal slot, one round, `n` rounds -/

variable (branch : Oracle.EstimateBranch) (a : ℝ)

/-- The estimate at the nominal point `(u_{ι,j}, Z^{[k]}(u_{ι,j}))`, centered by the rescaled cache.
A shared endpoint is not evaluated again; the placeholder is overwritten in `approxFillShared`. -/
def approxSlotProgram (previous : ApproxStored N M ι) (g : E × E) (i : Fin M) (j : Fin (N + 1)) :
    ScoreProgram ι E :=
  if i.val ≠ 0 ∧ j.val = 0 then .done 0 else
    (approxEstimateProgram branch (retainedNode hN mesh i j) a
      (approxStoredEval hN s mesh z m previous (retainedNode hN mesh i j)) g.1 g.2).map
      fun r => r.value - retainedCachedMean s m (retainedNode hN mesh i j)

/-- The nodal data of a round from the slot values: a shared endpoint takes the value of the
last node of the previous subinterval. -/
def approxFillShared (raw : Fin M → Fin (N + 1) → E) : Fin M → Fin (N + 1) → E :=
  fun i j => raw (approxOwner i j).1 (approxOwner i j).2

/-- The nodal data of one Picard update: every slot is read from the previous stored curve, and
only after all `c (M N + 1)` evaluations is the new curve stored. -/
def approxRoundDataProgram (previous : ApproxStored N M ι) (g : Fin M → Fin (N + 1) → E × E) :
    ScoreProgram ι (Fin M → Fin (N + 1) → E) :=
  (ScoreProgram.sequence M fun i => ScoreProgram.sequence (N + 1) fun j =>
      approxSlotProgram hN s mesh z m branch a previous (g i j) i j).map approxFillShared

/-- One Picard update, returning the new stored curve. -/
def approxRoundProgram (previous : ApproxStored N M ι) (g : Fin M → Fin (N + 1) → E × E) :
    ScoreProgram ι (ApproxStored N M ι) :=
  (approxRoundDataProgram hN s mesh z m branch a previous g).map some

/-- `K` rounds from the Euler curve, the latest round last; round `k` uses the array `g k`. -/
def approxIterationsProgram (g : ℕ → Fin M → Fin (N + 1) → E × E) :
    ℕ → ScoreProgram ι (ApproxStored N M ι)
  | 0 => .done none
  | K + 1 => (approxIterationsProgram g K).bind
      (fun previous => approxRoundProgram hN s mesh z m branch a previous (g K))

/-- The cached estimate `m̂_s^cache`, then `K` Picard rounds with `m̂_s^cache` as the frozen
cache.  The result keeps the cache's `Oracle.EstimateRun` (value and evaluations). -/
def approxPredictorProgram (gc : E × E) (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) :
    ScoreProgram ι (Oracle.EstimateRun (ι := ι) × ApproxStored N M ι) :=
  (approxEstimateProgram branch s a z gc.1 gc.2).bind fun cache =>
    (approxIterationsProgram hN s mesh z cache.value branch a g K).map fun stored => (cache, stored)

/-! ### Counts -/

theorem approxSlotProgram_exactCalls (previous : ApproxStored N M ι) (g : E × E)
    (i : Fin M) (j : Fin (N + 1)) :
    ExactCalls (approxSlotCount branch i j)
      (approxSlotProgram hN s mesh z m branch a previous g i j) := by
  unfold approxSlotProgram approxSlotCount
  split_ifs
  · exact ExactCalls.done _
  · exact (approxEstimateProgram_exactCalls _ _ _ _ _ _).map _

theorem approxSlotCount_sum (hM : 0 < M) :
    ∑ i : Fin M, ∑ j : Fin (N + 1), approxSlotCount branch i j =
      approxBranchCount branch * (M * N + 1) := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hrow0 (i : Fin (M' + 1)) (hi : i.val = 0) :
      ∑ j : Fin (N + 1), approxSlotCount branch i j = approxBranchCount branch * (N + 1) := by
    have : ∀ j : Fin (N + 1), approxSlotCount branch i j = approxBranchCount branch := by
      intro j
      simp [approxSlotCount, hi]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hrow1 (i : Fin (M' + 1)) (hi : i.val ≠ 0) :
      ∑ j : Fin (N + 1), approxSlotCount branch i j = approxBranchCount branch * N := by
    rw [Fin.sum_univ_succ]
    have h0 : approxSlotCount (N := N) branch i 0 = 0 := by simp [approxSlotCount, hi]
    have h1 : ∀ j : Fin N, approxSlotCount branch i j.succ = approxBranchCount branch := by
      intro j
      simp [approxSlotCount]
    simp only [h0, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add]
    ring
  rw [Fin.sum_univ_succ, hrow0 0 rfl]
  have : ∀ i : Fin M', ∑ j : Fin (N + 1), approxSlotCount branch i.succ j =
      approxBranchCount branch * N := fun i => hrow1 i.succ (by simp)
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem approxRoundDataProgram_exactCalls (hM : 0 < M) (previous : ApproxStored N M ι)
    (g : Fin M → Fin (N + 1) → E × E) :
    ExactCalls (approxBranchCount branch * (M * N + 1))
      (approxRoundDataProgram hN s mesh z m branch a previous g) := by
  have hin (i : Fin M) := approxExactCalls_sequenceSum (ι := ι) (N + 1)
    (fun j => approxSlotCount branch i j)
    (fun j => approxSlotProgram hN s mesh z m branch a previous (g i j) i j)
    (fun j => approxSlotProgram_exactCalls hN s mesh z m branch a previous (g i j) i j)
  have hout := approxExactCalls_sequenceSum (ι := ι) M
    (fun i => ∑ j : Fin (N + 1), approxSlotCount branch i j)
    (fun i => ScoreProgram.sequence (N + 1) fun j =>
      approxSlotProgram hN s mesh z m branch a previous (g i j) i j) hin
  rw [approxSlotCount_sum branch hM] at hout
  exact hout.map _

theorem approxRoundProgram_exactCalls (hM : 0 < M) (previous : ApproxStored N M ι)
    (g : Fin M → Fin (N + 1) → E × E) :
    ExactCalls (approxBranchCount branch * (M * N + 1))
      (approxRoundProgram hN s mesh z m branch a previous g) :=
  (approxRoundDataProgram_exactCalls hN s mesh z m branch a hM previous g).map _

theorem approxIterationsProgram_exactCalls (hM : 0 < M) (g : ℕ → Fin M → Fin (N + 1) → E × E)
    (K : ℕ) :
    ExactCalls (K * (approxBranchCount branch * (M * N + 1)))
      (approxIterationsProgram hN s mesh z m branch a g K) := by
  induction K with
  | zero => simpa [approxIterationsProgram] using (ExactCalls.done (none : ApproxStored N M ι))
  | succ K ih =>
    simpa [approxIterationsProgram, Nat.add_mul] using
      ih.bind _ (fun previous => approxRoundProgram_exactCalls hN s mesh z m branch a hM previous (g K))

/-- The cache costs `c`, each of the `K` rounds `c (M N + 1)`. -/
theorem approxPredictorProgram_exactCalls (hM : 0 < M) (gc : E × E)
    (g : ℕ → Fin M → Fin (N + 1) → E × E) (K : ℕ) :
    ExactCalls (approxBranchCount branch * (1 + K * (M * N + 1)))
      (approxPredictorProgram hN s mesh z branch a gc g K) := by
  have h := (approxEstimateProgram_exactCalls branch s a z gc.1 gc.2).bind
    (fun cache => (approxIterationsProgram hN s mesh z cache.value branch a g K).map
      fun stored => (cache, stored))
    (fun cache => (approxIterationsProgram_exactCalls hN s mesh z cache.value branch a hM g K).map _)
  unfold approxPredictorProgram
  convert h using 1
  ring

end SqrtDiffusion.Algorithm.Execution
