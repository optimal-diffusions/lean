import SqrtDiffusion.Algorithm.ControllerWeight

/-! # Explicit potential descendant cones

Every cone is the complete dyadic preorder below an actual address. The initial
cones flatten to the already constructed all-true forest, and coarse rejection
removes exactly its root and exposes its two disjoint child cones.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

private theorem complete_height (k : ℕ) : (DyadicTree.complete k).height = k := by
  induction k <;> simp_all [DyadicTree.complete, BinaryTree.height]

private def subtreeLabel (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (q : Fin (g.rootCount m)) (p : ℕ × ℕ)
    (h : p.1 ≤ g.fineDepth f ∧ p.2 < 2 ^ p.1) : g.PotentialAddress f m :=
  .inr ⟨q, ⟨⟨p.1, by omega⟩, ⟨p.2, h.2⟩⟩⟩

private def completeSubtree (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (q : Fin (g.rootCount m)) (fuel n j : ℕ) (hn : n + fuel ≤ g.fineDepth f)
    (hj : j < 2 ^ n) : List (g.PotentialAddress f m) :=
  (DyadicTree.nodes (DyadicTree.complete fuel) n j).pmap (g.subtreeLabel q)
    (fun _ hp => ⟨by have h := (DyadicTree.nodes_depth_bounds _ _ _ hp).2
                     rw [complete_height] at h
                     omega,
                   DyadicTree.nodes_index_bound _ _ _ hj hp⟩)

private theorem completeSubtree_zero (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (q : Fin (g.rootCount m)) (n j : ℕ) (hn : n + 0 ≤ g.fineDepth f)
    (hj : j < 2 ^ n) :
    g.completeSubtree q 0 n j hn hj = [g.subtreeLabel q (n, j) ⟨by omega, hj⟩] := rfl

private theorem completeSubtree_succ (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (q : Fin (g.rootCount m)) (fuel n j : ℕ) (hn : n + (fuel + 1) ≤ g.fineDepth f)
    (hj : j < 2 ^ n) :
    g.completeSubtree q (fuel + 1) n j hn hj =
      g.subtreeLabel q (n, j) ⟨by omega, hj⟩ ::
        (g.completeSubtree q fuel (n + 1) (2 * j) (by omega) (by rw [pow_succ]; omega) ++
         g.completeSubtree q fuel (n + 1) (2 * j + 1) (by omega) (by rw [pow_succ]; omega)) := by
  simp only [completeSubtree, DyadicTree.complete, DyadicTree.nodes,
    List.pmap_cons, List.pmap_append]

/-- Complete descendant preorder below one actual potential address. -/
def potentialSubtree (g : ShiftedGrid) {f : ℝ} {m : ℕ} :
    g.PotentialAddress f m → List (g.PotentialAddress f m)
  | .inl j => [.inl j]
  | .inr z => g.completeSubtree z.1 (g.fineDepth f - z.2.1.val) z.2.1.val z.2.2.val
      (by have := z.2.1.isLt; omega) z.2.2.isLt

@[simp] theorem potentialSubtree_boundary (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (j : Fin (g.boundaryCount f m)) : g.potentialSubtree (.inl j) = [.inl j] := rfl

/-- The cone of a coarse address is its root followed by the actual two child cones. -/
theorem potentialSubtree_coarse (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (a : g.CoarseAddress f m) :
    g.potentialSubtree (g.coarseInclusion a) = g.coarseInclusion a ::
      (g.potentialSubtree (g.coarseLeft a) ++ g.potentialSubtree (g.coarseRight a)) := by
  have hn := a.2.1.isLt
  have he : g.fineDepth f - a.2.1.val = (g.fineDepth f - (a.2.1.val + 1)) + 1 := by omega
  simp only [potentialSubtree, coarseInclusion, coarseLeft, coarseRight, Fin.val_castSucc]
  simp only [he, completeSubtree_succ]
  rfl

theorem potentialSubtree_final (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (z : g.RootAddress f m) (hz : z.2.1.val = g.fineDepth f) :
    g.potentialSubtree (.inr z) = [.inr z] := by
  have he : g.fineDepth f - z.2.1.val = 0 := by omega
  simp only [potentialSubtree, he, completeSubtree_zero]
  rfl

theorem potentialSubtree_fine (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (z : g.PotentialAddress f m) (hz : (g.intervalView z).length ≤ f) :
    g.potentialSubtree z = [z] := by
  cases z with
  | inl j => rfl
  | inr z => exact g.potentialSubtree_final z ((g.rootAddress_fine_iff hf z).1 hz)

/-- The explicit preorder begins with its root. -/
theorem potentialSubtree_eq_cons_tail (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (z : g.PotentialAddress f m) :
    g.potentialSubtree z = z :: (g.potentialSubtree z).tail := by
  cases z with
  | inl j => rfl
  | inr z =>
    have hh (fuel n j : ℕ) (hn : n + fuel ≤ g.fineDepth f) (hj : j < 2 ^ n) :
        g.completeSubtree z.1 fuel n j hn hj =
          g.subtreeLabel z.1 (n, j) ⟨by omega, hj⟩ ::
            (g.completeSubtree z.1 fuel n j hn hj).tail := by
      cases fuel <;> rfl
    exact hh _ _ _ (by have := z.2.1.isLt; omega) z.2.2.isLt

theorem potentialSubtree_self_mem (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (z : g.PotentialAddress f m) : z ∈ g.potentialSubtree z := by
  cases z with
  | inl j => simp
  | inr z =>
    unfold potentialSubtree completeSubtree
    exact List.mem_pmap.2 ⟨(z.2.1.val, z.2.2.val), DyadicTree.current_mem_nodes _ _ _, rfl⟩

theorem potentialSubtree_nodup (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (z : g.PotentialAddress f m) : (g.potentialSubtree z).Nodup := by
  cases z with
  | inl j => simp
  | inr z =>
    unfold potentialSubtree completeSubtree
    apply List.Nodup.pmap
    · intro p hp r hr h
      have he := Sum.inr.inj h
      exact Prod.ext (congrArg (fun z : g.RootAddress f m => z.2.1.val) he)
        (congrArg (fun z : g.RootAddress f m => z.2.2.val) he)
    · exact DyadicTree.nodes_nodup _ g (g.rootIndex z.1) _ _

theorem potentialSubtree_parent_not_children (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (a : g.CoarseAddress f m) :
    g.coarseInclusion a ∉ g.potentialSubtree (g.coarseLeft a) ++
      g.potentialSubtree (g.coarseRight a) := by
  have h := g.potentialSubtree_nodup (g.coarseInclusion a)
  rw [g.potentialSubtree_coarse] at h
  exact (List.nodup_cons.1 h).1

theorem potentialSubtree_children_disjoint (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (a : g.CoarseAddress f m) :
    List.Disjoint (g.potentialSubtree (g.coarseLeft a)) (g.potentialSubtree (g.coarseRight a)) := by
  have h := g.potentialSubtree_nodup (g.coarseInclusion a)
  rw [g.potentialSubtree_coarse] at h
  have hd := (List.nodup_append.1 (List.nodup_cons.1 h).2).2.2
  exact List.disjoint_left.2 (fun z hz hz' => hd z hz z hz' rfl)

private theorem rootTraversal_nodes_pmap (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (q : Fin (g.rootCount m)) :
    g.rootTraversal bits q .nodes =
      (DyadicTree.nodes (g.rootShape bits q) 0 0).pmap (g.subtreeLabel q)
        (fun _ hp => g.rootShape_pair_bounds bits q .nodes hp) := by
  rw [List.pmap_eq_map_attach]
  rfl

private theorem completeSubtree_seed (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (q : Fin (g.rootCount m)) :
    g.potentialSubtree (g.seedAddress (f := f) (.inr q)) = g.rootTraversal (fun _ => true) q .nodes := by
  rw [g.rootTraversal_nodes_pmap]
  simp only [potentialSubtree, seedAddress, Nat.sub_zero, completeSubtree, g.rootShape_all_true]


theorem potentialSubtree_seed (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (s : g.ForestSeed f m) :
    g.potentialSubtree (g.seedAddress s) = g.seedTraversal (fun _ => true) .nodes s := by
  cases s with
  | inl j => rfl
  | inr q => exact g.completeSubtree_seed q

/-- The initial cones are exactly the existing complete forest, in its actual order. -/
theorem potentialSubtree_initial_eq_forestNodes (g : ShiftedGrid) {f : ℝ}
    (hf : 0 < f) (m : ℕ) :
    ((g.forestSeeds hf m).map g.seedAddress).flatMap g.potentialSubtree =
      g.forestNodes hf (fun _ => true) := by
  simp only [List.flatMap_map, g.potentialSubtree_seed,
    forestNodes, forestTraversal]

theorem potentialSubtree_initial_nodup (g : ShiftedGrid) {f : ℝ}
    (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    (((g.forestSeeds hf m).map g.seedAddress).flatMap g.potentialSubtree).Nodup := by
  rw [g.potentialSubtree_initial_eq_forestNodes]
  exact g.forestNodes_nodup hf hm (fun _ => true)

end SqrtDiffusion.Algorithm.ShiftedGrid
