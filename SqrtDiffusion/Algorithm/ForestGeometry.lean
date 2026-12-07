import SqrtDiffusion.Algorithm.PrunedForest

/-! # Ordered frontier partition and derived eligibility -/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

theorem rootTraversal_subset_nodes (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (q : Fin (g.rootCount m)) (kind : TreeTraversal) :
    g.rootTraversal bits q kind ⊆ g.rootTraversal bits q .nodes := by
  intro z hz
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hz
  let r : {p // p ∈ DyadicTree.nodes (g.rootShape bits q) 0 0} :=
    ⟨p.val, kind.raw_subset_nodes _ _ _ p.property⟩
  exact List.mem_map.2 ⟨r, List.mem_attach _ _, rfl⟩

theorem seedTraversal_subset_nodes (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) (s : g.ForestSeed f m) :
    g.seedTraversal bits kind s ⊆ g.seedTraversal bits .nodes s := by
  cases s with
  | inl j => cases kind <;> simp [seedTraversal, TreeTraversal.boundary]
  | inr q => exact g.rootTraversal_subset_nodes bits q kind

theorem forestTraversal_subset_nodes (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) :
    g.forestTraversal hf bits kind ⊆ g.forestNodes hf bits := by
  intro z hz
  obtain ⟨s, hs, hz⟩ := List.mem_flatMap.1 hz
  exact List.mem_flatMap.2 ⟨s, hs, g.seedTraversal_subset_nodes bits kind s hz⟩

theorem seedLeaves_chain (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits : g.RejectionChoice f m) (s : g.ForestSeed f m) :
    IntervalChain (g.seedView s).left
      ((g.seedTraversal bits .leaves s).map g.intervalView) (g.seedView s).right := by
  cases s with
  | inl j =>
    exact IntervalChain.cons _ ((g.rootPartition_chain hf hm).member_bounds
      (g.seedView_mem hf (.inl j))).2.1 (IntervalChain.nil _)
  | inr q =>
    rw [seedTraversal, g.rootTraversal_view]
    simpa only [TreeTraversal.raw, g.descendantView_zero, seedView] using
      DyadicTree.leaves_chain (g.rootShape bits q) g (g.rootIndex q) 0 0

private theorem flatten_leaf_chains (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) (seeds : List (g.ForestSeed f m))
    {a b : ℝ} (h : IntervalChain a (seeds.map g.seedView) b) :
    IntervalChain a ((seeds.flatMap (g.seedTraversal bits .leaves)).map g.intervalView) b := by
  induction seeds generalizing a with
  | nil => simpa using h
  | cons s ss ih =>
    cases h with
    | cons _ _ ht =>
      simp only [List.flatMap_cons, List.map_append]
      exact (g.seedLeaves_chain hf hm bits s).append (ih ht)

theorem forestLeaves_chain (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits : g.RejectionChoice f m) :
    IntervalChain g.origin ((g.forestLeaves hf bits).map g.intervalView) g.terminal := by
  apply g.flatten_leaf_chains hf hm bits
  rw [g.forestSeeds_view]
  exact g.rootPartition_chain hf hm

theorem forestLeaves_nonempty (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits : g.RejectionChoice f m) : g.forestLeaves hf bits ≠ [] := by
  intro h
  have hn := (g.forestLeaves_chain hf hm bits).nonempty_of_lt g.origin_lt_terminal
  exact hn (by simp [h])

theorem forestLeaves_nodup (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits : g.RejectionChoice f m) : (g.forestLeaves hf bits).Nodup :=
  List.Nodup.of_map _ (g.forestLeaves_chain hf hm bits).nodup

/-- Each initial seed is replaced by a chain with exactly that seed's endpoints. -/
theorem forestLeaves_refines_initial (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) :
    (g.forestSeeds hf m).map g.seedView = g.rootPartition f m ∧
      ∀ s ∈ g.forestSeeds hf m, IntervalChain (g.seedView s).left
        ((g.seedTraversal bits .leaves s).map g.intervalView) (g.seedView s).right :=
  ⟨g.forestSeeds_view hf m, fun s _ => g.seedLeaves_chain hf hm bits s⟩

theorem rootSplit_property (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) (q : Fin (g.rootCount m))
    {z : g.PotentialAddress f m} (hz : z ∈ g.rootTraversal bits q .splits) :
    f < (g.intervalView z).length ∧ ∃ a : g.CoarseAddress f m,
      g.coarseInclusion a = z ∧ bits a = true := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hz
  have hp := DyadicTree.prune_split_property (g.rejectionAt bits q) (g.fineDepth f) 0 0 p.property
  have hn : p.val.1 < g.fineDepth f := by simpa using hp.1
  have hj := (g.rootShape_pair_bounds bits q .splits p.property).2
  let a : g.CoarseAddress f m := ⟨q, ⟨⟨p.val.1, hn⟩, ⟨p.val.2, hj⟩⟩⟩
  refine ⟨?_, a, rfl, ?_⟩
  · exact (g.rootAddress_coarse_iff hf _).2 hn
  · simpa only [rejectionAt, dite_eq_left hn, dite_eq_left hj] using hp.2

theorem forestSplit_property (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) {z : g.PotentialAddress f m}
    (hz : z ∈ g.forestSplits hf bits) :
    f < (g.intervalView z).length ∧ ∃ a : g.CoarseAddress f m,
      g.coarseInclusion a = z ∧ bits a = true := by
  obtain ⟨s, _, hz⟩ := List.mem_flatMap.1 hz
  cases s with
  | inl j => simp [seedTraversal, TreeTraversal.boundary] at hz
  | inr q => exact g.rootSplit_property hf bits q hz

theorem rootLeaf_property (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) (q : Fin (g.rootCount m))
    {z : g.PotentialAddress f m} (hz : z ∈ g.rootTraversal bits q .leaves) :
    (g.intervalView z).length ≤ f ∨ ∃ a : g.CoarseAddress f m,
      g.coarseInclusion a = z ∧ bits a = false := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hz
  have hp := DyadicTree.prune_leaf_property (g.rejectionAt bits q) (g.fineDepth f) 0 0 p.property
  rcases hp with hd | ⟨hn, hb⟩
  · exact Or.inl ((g.rootAddress_fine_iff hf _).2 (by simpa using hd))
  · have hn' : p.val.1 < g.fineDepth f := by simpa using hn
    have hj := (g.rootShape_pair_bounds bits q .leaves p.property).2
    let a : g.CoarseAddress f m := ⟨q, ⟨⟨p.val.1, hn'⟩, ⟨p.val.2, hj⟩⟩⟩
    exact Or.inr ⟨a, rfl, by simpa only [rejectionAt, dite_eq_left hn', dite_eq_left hj] using hb⟩

theorem forestLeaf_property (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits : g.RejectionChoice f m) {z : g.PotentialAddress f m}
    (hz : z ∈ g.forestLeaves hf bits) :
    (g.intervalView z).length ≤ f ∨ ∃ a : g.CoarseAddress f m,
      g.coarseInclusion a = z ∧ bits a = false := by
  obtain ⟨s, _, hz⟩ := List.mem_flatMap.1 hz
  cases s with
  | inl j =>
    have he : z = .inl j := List.mem_singleton.1 hz
    subst z
    exact Or.inl (g.boundaryCells_fine hf hm (List.get_mem _ j)).2
  | inr q => exact g.rootLeaf_property hf bits q hz

end SqrtDiffusion.Algorithm.ShiftedGrid
