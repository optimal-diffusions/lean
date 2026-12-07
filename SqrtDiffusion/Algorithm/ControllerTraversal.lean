import SqrtDiffusion.Algorithm.ControllerSubtree

/-! # Pruned traversals below arbitrary pending addresses

This is an adapter of the immutable raw dyadic prune and root-label definitions.
Bits are ordinary address data. No valid-traversal or termination certificate is
supplied. Its initial flattening is exactly the existing geometric forest.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

private def traversalLabel (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (q : Fin (g.rootCount m)) (p : ℕ × ℕ)
    (h : p.1 ≤ g.fineDepth f ∧ p.2 < 2 ^ p.1) : g.PotentialAddress f m :=
  .inr ⟨q, ⟨⟨p.1, by omega⟩, ⟨p.2, h.2⟩⟩⟩

private def prunedRootTraversal (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal)
    (q : Fin (g.rootCount m)) (fuel n j : ℕ) (hn : n + fuel ≤ g.fineDepth f)
    (hj : j < 2 ^ n) : List (g.PotentialAddress f m) :=
  (kind.raw (DyadicTree.prune (g.rejectionAt bits q) fuel n j) n j).pmap (g.traversalLabel q)
    (fun _ hp =>
      let hnodes := kind.raw_subset_nodes _ _ _ hp
      ⟨by have hd := (DyadicTree.nodes_depth_bounds _ _ _ hnodes).2
          have ht := DyadicTree.prune_height_le (g.rejectionAt bits q) fuel n j
          omega,
        DyadicTree.nodes_index_bound _ _ _ hj hnodes⟩)

/-- Pruned nodes, leaves or splits below an actual potential address. -/
def potentialTraversal (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) :
    g.PotentialAddress f m → List (g.PotentialAddress f m)
  | .inl j => kind.boundary (.inl j)
  | .inr z => g.prunedRootTraversal bits kind z.1
      (g.fineDepth f - z.2.1.val) z.2.1.val z.2.2.val
      (by have := z.2.1.isLt; omega) z.2.2.isLt

@[simp] theorem potentialTraversal_boundary (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) (j : Fin (g.boundaryCount f m)) :
    g.potentialTraversal bits kind (.inl j) = kind.boundary (.inl j) := rfl

/-- Actual bit-sensitive recursion, including the empty split traversal at a leaf. -/
theorem potentialTraversal_coarse (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) (a : g.CoarseAddress f m) :
    g.potentialTraversal bits kind (g.coarseInclusion a) =
      if bits a then
        match kind with
        | .nodes | .splits => g.coarseInclusion a ::
            (g.potentialTraversal bits kind (g.coarseLeft a) ++
              g.potentialTraversal bits kind (g.coarseRight a))
        | .leaves => g.potentialTraversal bits kind (g.coarseLeft a) ++
            g.potentialTraversal bits kind (g.coarseRight a)
      else kind.boundary (g.coarseInclusion a) := by
  have hn := a.2.1.isLt
  have hj := a.2.2.isLt
  have he : g.fineDepth f - a.2.1.val = g.fineDepth f - (a.2.1.val + 1) + 1 := by omega
  have hb : g.rejectionAt bits a.1 a.2.1.val a.2.2.val = bits a := by
    simp only [rejectionAt, dite_eq_left hn, dite_eq_left hj]
  simp only [potentialTraversal, coarseInclusion, coarseLeft, coarseRight, Fin.val_castSucc]
  simp only [he, prunedRootTraversal, DyadicTree.prune, hb]
  split_ifs <;> cases kind <;>
    simp only [TreeTraversal.raw, TreeTraversal.boundary, DyadicTree.nodes,
      DyadicTree.leaves, DyadicTree.splits, List.pmap_cons, List.pmap_append, List.pmap_nil]
  all_goals rfl

theorem potentialNodes_coarse_true (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (a : g.CoarseAddress f m) (ha : bits a = true) :
    g.potentialTraversal bits .nodes (g.coarseInclusion a) = g.coarseInclusion a ::
      (g.potentialTraversal bits .nodes (g.coarseLeft a) ++
        g.potentialTraversal bits .nodes (g.coarseRight a)) := by
  simp only [g.potentialTraversal_coarse, ha, ↓reduceIte]

theorem potentialNodes_coarse_false (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (a : g.CoarseAddress f m) (ha : bits a = false) :
    g.potentialTraversal bits .nodes (g.coarseInclusion a) = [g.coarseInclusion a] := by
  simp only [g.potentialTraversal_coarse, ha, Bool.false_eq_true, ↓reduceIte,
    TreeTraversal.boundary]

theorem potentialLeaves_coarse_true (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (a : g.CoarseAddress f m) (ha : bits a = true) :
    g.potentialTraversal bits .leaves (g.coarseInclusion a) =
      g.potentialTraversal bits .leaves (g.coarseLeft a) ++
        g.potentialTraversal bits .leaves (g.coarseRight a) := by
  simp only [g.potentialTraversal_coarse, ha, ↓reduceIte]

theorem potentialLeaves_coarse_false (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (a : g.CoarseAddress f m) (ha : bits a = false) :
    g.potentialTraversal bits .leaves (g.coarseInclusion a) = [g.coarseInclusion a] := by
  simp only [g.potentialTraversal_coarse, ha, Bool.false_eq_true, ↓reduceIte,
    TreeTraversal.boundary]

theorem potentialTraversal_final (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) (z : g.RootAddress f m)
    (hz : z.2.1.val = g.fineDepth f) :
    g.potentialTraversal bits kind (.inr z) = kind.boundary (.inr z) := by
  have he : g.fineDepth f - z.2.1.val = 0 := by omega
  simp only [potentialTraversal, he, prunedRootTraversal, DyadicTree.prune]
  cases kind <;> rfl

theorem potentialTraversal_fine (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal)
    (z : g.PotentialAddress f m) (hz : (g.intervalView z).length ≤ f) :
    g.potentialTraversal bits kind z = kind.boundary z := by
  cases z with
  | inl j => rfl
  | inr z => exact g.potentialTraversal_final bits kind z ((g.rootAddress_fine_iff hf z).1 hz)

/-- A pruned node preorder always begins with the actual requested address. -/
theorem potentialNodes_eq_cons_tail (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (z : g.PotentialAddress f m) :
    g.potentialTraversal bits .nodes z = z :: (g.potentialTraversal bits .nodes z).tail := by
  cases z with
  | inl j => rfl
  | inr z =>
    by_cases hn : z.2.1.val < g.fineDepth f
    · let a : g.CoarseAddress f m := ⟨z.1, ⟨⟨z.2.1.val, hn⟩, z.2.2⟩⟩
      have he : g.potentialTraversal bits .nodes (g.coarseInclusion a) =
          g.coarseInclusion a :: (g.potentialTraversal bits .nodes (g.coarseInclusion a)).tail := by
        simp only [g.potentialTraversal_coarse]
        split_ifs <;> rfl
      exact he
    · have hz : z.2.1.val = g.fineDepth f := by have := z.2.1.isLt; omega
      rw [g.potentialTraversal_final bits .nodes z hz]
      rfl

theorem potentialNodes_self_mem (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (z : g.PotentialAddress f m) :
    z ∈ g.potentialTraversal bits .nodes z := by
  rw [g.potentialNodes_eq_cons_tail]
  exact List.mem_cons_self

private theorem rootTraversal_pmap (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) (q : Fin (g.rootCount m)) :
    g.rootTraversal bits q kind =
      (kind.raw (g.rootShape bits q) 0 0).pmap (g.traversalLabel q)
        (fun _ hp => g.rootShape_pair_bounds bits q kind hp) := by
  rw [List.pmap_eq_map_attach]
  rfl

theorem potentialTraversal_seed (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) (s : g.ForestSeed f m) :
    g.potentialTraversal bits kind (g.seedAddress s) = g.seedTraversal bits kind s := by
  cases s with
  | inl j => rfl
  | inr q =>
    rw [seedTraversal, g.rootTraversal_pmap]
    rfl

/-- Exact equality with the established forest traversal, in its existing seed order. -/
theorem potentialTraversal_initial_eq_forestTraversal (g : ShiftedGrid) {f : ℝ}
    (hf : 0 < f) {m : ℕ} (bits : g.RejectionChoice f m) (kind : TreeTraversal) :
    ((g.forestSeeds hf m).map g.seedAddress).flatMap (g.potentialTraversal bits kind) =
      g.forestTraversal hf bits kind := by
  simp only [List.flatMap_map, g.potentialTraversal_seed, forestTraversal]

end SqrtDiffusion.Algorithm.ShiftedGrid
