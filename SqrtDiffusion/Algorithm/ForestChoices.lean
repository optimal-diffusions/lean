import SqrtDiffusion.Algorithm.ForestCounts

/-! # Extreme choices and invariance under unvisited bits -/

noncomputable section
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.ShiftedGrid

theorem rootShape_all_false (g : ShiftedGrid) {f : ℝ} {m : ℕ} (q : Fin (g.rootCount m)) :
    g.rootShape (f := f) (fun _ => false) q = .nil := by
  have h : g.rejectionAt (f := f) (fun _ => false) q = fun _ _ => false := by
    funext n j
    simp [rejectionAt]
  rw [rootShape, h, DyadicTree.prune_all_false]

private theorem bounded_true_prune (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (q : Fin (g.rootCount m)) (fuel n j : ℕ) (hn : n + fuel ≤ g.fineDepth f)
    (hj : j < 2 ^ n) :
    DyadicTree.prune (g.rejectionAt (f := f) (fun _ => true) q) fuel n j =
      DyadicTree.complete fuel := by
  induction fuel generalizing n j with
  | zero => rfl
  | succ fuel ih =>
    have hd : n < g.fineDepth f := by omega
    simp only [DyadicTree.prune, rejectionAt, dite_eq_left hd, dite_eq_left hj,
      ↓reduceIte, DyadicTree.complete]
    congr 1
    · apply ih _ _ (by omega)
      rw [pow_succ]
      omega
    · apply ih _ _ (by omega)
      rw [pow_succ]
      omega

theorem rootShape_all_true (g : ShiftedGrid) {f : ℝ} {m : ℕ} (q : Fin (g.rootCount m)) :
    g.rootShape (f := f) (fun _ => true) q = DyadicTree.complete (g.fineDepth f) :=
  g.bounded_true_prune q _ 0 0 (by simp) (by simp)

theorem seedLeaves_all_false_view (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (s : g.ForestSeed f m) :
    (g.seedTraversal (fun _ => false) .leaves s).map g.intervalView = [g.seedView s] := by
  cases s with
  | inl j => rfl
  | inr q =>
    rw [seedTraversal, g.rootTraversal_view, g.rootShape_all_false]
    simp only [TreeTraversal.raw, DyadicTree.leaves, List.map_singleton, g.descendantView_zero]
    rfl

theorem forestLeaves_all_false (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) (m : ℕ) :
    (g.forestLeaves hf (m := m) (fun _ => false)).map g.intervalView = g.rootPartition f m := by
  rw [← g.forestSeeds_view hf m]
  unfold forestLeaves forestTraversal
  rw [List.map_flatMap]
  simp only [g.seedLeaves_all_false_view, ← List.map_eq_flatMap]

theorem forestSplits_all_true (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    (g.forestSplits hf (m := m) (fun _ => true)).length =
      g.rootCount m * (2 ^ g.fineDepth f - 1) := by
  rw [g.forestSplits_length_sum hf hm]
  simp only [g.rootShape_all_true, DyadicTree.complete_splits,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem forestLeaves_all_true_count (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    (g.forestLeaves hf (m := m) (fun _ => true)).length =
      g.boundaryCount f m + g.rootCount m * 2 ^ g.fineDepth f := by
  rw [g.forestLeaves_length hf hm, g.initial_count_boundary_add_roots hf m,
    g.forestSplits_all_true hf hm]
  have hp : 0 < (2 : ℕ) ^ g.fineDepth f := by positivity
  have hh : 2 ^ g.fineDepth f = (2 ^ g.fineDepth f - 1) + 1 := by omega
  conv_rhs => rw [hh, Nat.mul_add, Nat.mul_one]
  omega

theorem forestNodes_all_true_count (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    (g.forestNodes hf (m := m) (fun _ => true)).length = Fintype.card (g.PotentialAddress f m) := by
  rw [g.forestNodes_length hf hm, g.initial_count_boundary_add_roots hf m,
    g.forestSplits_all_true hf hm, g.potentialAddress_card]
  have hp : 0 < (2 : ℕ) ^ g.fineDepth f := by positivity
  have hh : 2 ^ (g.fineDepth f + 1) - 1 = 2 * (2 ^ g.fineDepth f - 1) + 1 := by
    rw [pow_succ]
    omega
  rw [hh]
  ring

/-- All-true pruning visits every actual potential interval, with no duplicates. -/
theorem forestNodes_all_true_complete (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (hm : 1 ≤ m) (z : g.PotentialAddress f m) :
    z ∈ g.forestNodes hf (fun _ => true) := by
  classical
  have hn := g.forestNodes_nodup hf hm (fun _ => true)
  have hc := g.forestNodes_all_true_count hf hm
  have he : (g.forestNodes hf (m := m) (fun _ => true)).toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa only [Finset.card_univ, List.toFinset_card_of_nodup hn] using hc.ge
  have : z ∈ (g.forestNodes hf (fun _ => true)).toFinset := by rw [he]; exact Finset.mem_univ _
  exact List.mem_toFinset.1 this

theorem rootShape_congr_visited (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits other : g.RejectionChoice f m)
    (h : ∀ a : g.CoarseAddress f m, g.coarseInclusion a ∈ g.forestNodes hf bits → bits a = other a)
    (q : Fin (g.rootCount m)) : g.rootShape bits q = g.rootShape other q := by
  apply DyadicTree.prune_congr_on_visited
  intro p hp hd
  have hn : p.1 < g.fineDepth f := by simpa using hd
  have hj := (g.rootShape_pair_bounds bits q .nodes hp).2
  let a : g.CoarseAddress f m := ⟨q, ⟨⟨p.1, hn⟩, ⟨p.2, hj⟩⟩⟩
  have ha : g.coarseInclusion a ∈ g.forestNodes hf bits := by
    apply List.mem_flatMap.2
    refine ⟨.inr q, g.mem_forestSeeds hf hm _, ?_⟩
    exact List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
  simpa only [rejectionAt, dite_eq_left hn, dite_eq_left hj] using h a ha

theorem stoppingForest_congr_visited (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits other : g.RejectionChoice f m)
    (h : ∀ a : g.CoarseAddress f m, g.coarseInclusion a ∈ g.forestNodes hf bits → bits a = other a) :
    g.stoppingForest hf bits = g.stoppingForest hf other := by
  apply List.map_congr_left
  intro s _
  cases s with
  | inl j => rfl
  | inr q => exact congrArg (fun t => ((.inr q : g.ForestSeed f m), t)) (g.rootShape_congr_visited hf hm bits other h q)

theorem rootTraversal_congr (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits other : g.RejectionChoice f m) (q : Fin (g.rootCount m))
    (h : g.rootShape bits q = g.rootShape other q) (kind : TreeTraversal) :
    g.rootTraversal bits q kind = g.rootTraversal other q kind := by
  have hinj : Function.Injective (@intervalView g f m) := by
    intro z w he
    exact g.potential_endpoints_injective hf hm (congrArg (fun v : InitialCell => (v.left, v.right)) he)
  apply hinj.list_map
  rw [g.rootTraversal_view, g.rootTraversal_view, h]

theorem forestTraversal_congr_visited (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits other : g.RejectionChoice f m)
    (h : ∀ a : g.CoarseAddress f m, g.coarseInclusion a ∈ g.forestNodes hf bits → bits a = other a)
    (kind : TreeTraversal) : g.forestTraversal hf bits kind = g.forestTraversal hf other kind := by
  unfold forestTraversal
  congr 1
  funext s
  cases s with
  | inl j => rfl
  | inr q => exact g.rootTraversal_congr hf hm bits other q (g.rootShape_congr_visited hf hm bits other h q) kind

/-- With no roots the entire frontier is the unchanged whole-window fine list. -/
theorem forestLeaves_of_no_roots (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hn : g.lastRootIndex m < g.firstRootIndex) (bits : g.RejectionChoice f m) :
    (g.forestLeaves hf bits).map g.intervalView = fineStrip g.origin g.terminal f .wholeWindowStrip := by
  have hc : bits = fun _ => false := by
    funext a
    have := a.1.isLt
    have hz := g.rootCount_zero hn
    omega
  rw [hc, g.forestLeaves_all_false hf m]
  simp only [rootPartition, ite_eq_right (not_le_of_gt hn)]

end SqrtDiffusion.Algorithm.ShiftedGrid
