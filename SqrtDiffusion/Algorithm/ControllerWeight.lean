import SqrtDiffusion.Algorithm.ExactStoppingForest

/-! # A decreasing weight for the bounded adaptive controller

The weight counts the full potential subtree below a pending address. It uses
only the immutable potential carrier and its prescribed binary children. It
bounds controller interactions, not the runtime or query cost of local code.
-/

noncomputable section
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.ShiftedGrid

/-- Number of potential addresses in the full subtree below an address. -/
def potentialWeight (g : ShiftedGrid) {f : ℝ} {m : ℕ} : g.PotentialAddress f m → ℕ
  | .inl _ => 1
  | .inr z => 2 ^ (g.fineDepth f - z.2.1.val + 1) - 1

/-- Sum of the remaining full-subtree weights in a pending frontier. -/
def frontierWeight (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (pending : List (g.PotentialAddress f m)) : ℕ :=
  (pending.map g.potentialWeight).sum

@[simp] theorem potentialWeight_boundary (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (j : Fin (g.boundaryCount f m)) : g.potentialWeight (.inl j) = 1 := rfl

@[simp] theorem potentialWeight_root (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (z : g.RootAddress f m) :
    g.potentialWeight (.inr z) = 2 ^ (g.fineDepth f - z.2.1.val + 1) - 1 := rfl

theorem potentialWeight_pos (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (z : g.PotentialAddress f m) : 0 < g.potentialWeight z := by
  cases z with
  | inl j => simp
  | inr z =>
    simp only [potentialWeight_root, pow_succ]
    have h : 0 < (2 : ℕ) ^ (g.fineDepth f - z.2.1.val) := by positivity
    omega

/-- Splitting removes exactly the parent from its full potential subtree. -/
theorem potentialWeight_coarseInclusion (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (a : g.CoarseAddress f m) :
    g.potentialWeight (g.coarseInclusion a) =
      1 + g.potentialWeight (g.coarseLeft a) + g.potentialWeight (g.coarseRight a) := by
  have hn := a.2.1.isLt
  have he : g.fineDepth f - a.2.1.val + 1 =
      (g.fineDepth f - (a.2.1.val + 1) + 1) + 1 := by omega
  simp only [potentialWeight, coarseInclusion, coarseLeft, coarseRight, Fin.val_castSucc]
  rw [he, pow_succ]
  have hp : 0 < (2 : ℕ) ^ (g.fineDepth f - (a.2.1.val + 1) + 1) := by positivity
  omega

@[simp] theorem frontierWeight_nil (g : ShiftedGrid) {f : ℝ} {m : ℕ} :
    g.frontierWeight ([] : List (g.PotentialAddress f m)) = 0 := rfl

@[simp] theorem frontierWeight_cons (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (z : g.PotentialAddress f m) (pending : List (g.PotentialAddress f m)) :
    g.frontierWeight (z :: pending) = g.potentialWeight z + g.frontierWeight pending := rfl

@[simp] theorem frontierWeight_append (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (left right : List (g.PotentialAddress f m)) :
    g.frontierWeight (left ++ right) = g.frontierWeight left + g.frontierWeight right := by
  simp [frontierWeight]

theorem frontierWeight_accept_lt (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (z : g.PotentialAddress f m) (pending : List (g.PotentialAddress f m)) :
    g.frontierWeight pending < g.frontierWeight (z :: pending) := by
  rw [g.frontierWeight_cons]
  exact Nat.lt_add_of_pos_left (g.potentialWeight_pos z)

/-- A coarse rejection spends one unit of potential-frontier weight. -/
theorem frontierWeight_reject_eq (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (a : g.CoarseAddress f m) (pending : List (g.PotentialAddress f m)) :
    g.frontierWeight (g.coarseInclusion a :: pending) =
      1 + g.frontierWeight (g.coarseLeft a :: g.coarseRight a :: pending) := by
  simp only [g.frontierWeight_cons, g.potentialWeight_coarseInclusion]
  omega

theorem frontierWeight_reject_lt (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (a : g.CoarseAddress f m) (pending : List (g.PotentialAddress f m)) :
    g.frontierWeight (g.coarseLeft a :: g.coarseRight a :: pending) <
      g.frontierWeight (g.coarseInclusion a :: pending) := by
  rw [g.frontierWeight_reject_eq]
  omega

/-- The initial ordered seed frontier has exactly the full potential-family weight. -/
theorem frontierWeight_initial_eq_card (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (hm : 1 ≤ m) :
    g.frontierWeight ((g.forestSeeds hf m).map g.seedAddress) =
      Fintype.card (g.PotentialAddress f m) := by
  classical
  unfold frontierWeight
  rw [List.map_map]
  have hperm := (g.forestSeeds_perm_univ hf hm).map (g.potentialWeight ∘ g.seedAddress)
  rw [hperm.sum_eq]
  rw [g.potentialAddress_card]
  simp [Fintype.sum_sum_type, seedAddress, potentialWeight]

end SqrtDiffusion.Algorithm.ShiftedGrid
