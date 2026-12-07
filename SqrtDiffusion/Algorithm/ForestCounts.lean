import SqrtDiffusion.Algorithm.ForestGeometry

/-! # Exact forest identities and finite upper bounds -/

noncomputable section
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.ShiftedGrid

theorem forestTraversal_length_sum (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) (kind : TreeTraversal) :
    (g.forestTraversal hf bits kind).length =
      ∑ s : g.ForestSeed f m, (g.seedTraversal bits kind s).length := by
  classical
  rw [forestTraversal, List.length_flatMap]
  have he : (g.forestSeeds hf m).toFinset = Finset.univ := by
    ext s
    simp [g.mem_forestSeeds hf hm]
  rw [← List.sum_toFinset _ (g.forestSeeds_nodup hf hm), he]

theorem forestSplits_length_sum (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) :
    (g.forestSplits hf bits).length = ∑ q : Fin (g.rootCount m), (g.rootShape bits q).numNodes := by
  rw [forestTraversal_length_sum g hf hm bits .splits, Fintype.sum_sum_type]
  simp only [seedTraversal, TreeTraversal.boundary, List.length_nil, Finset.sum_const_zero,
    zero_add, g.rootTraversal_length, TreeTraversal.raw, DyadicTree.splits_length]

theorem forestLeaves_length (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) :
    (g.forestLeaves hf bits).length = (g.rootPartition f m).length + (g.forestSplits hf bits).length := by
  rw [g.initial_count_boundary_add_roots hf m, g.forestSplits_length_sum hf hm bits,
    forestTraversal_length_sum g hf hm bits .leaves, Fintype.sum_sum_type]
  simp only [seedTraversal, TreeTraversal.boundary, List.length_singleton,
    g.rootTraversal_length, TreeTraversal.raw, DyadicTree.leaves_length,
    BinaryTree.numLeaves_eq_numNodes_succ, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

theorem forestNodes_length (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) :
    (g.forestNodes hf bits).length = (g.rootPartition f m).length + 2 * (g.forestSplits hf bits).length := by
  rw [g.initial_count_boundary_add_roots hf m, g.forestSplits_length_sum hf hm bits,
    forestTraversal_length_sum g hf hm bits .nodes, Fintype.sum_sum_type]
  simp only [seedTraversal, TreeTraversal.boundary, List.length_singleton,
    g.rootTraversal_length, TreeTraversal.raw, DyadicTree.nodes_length,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

theorem forestSplits_le (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) :
    (g.forestSplits hf bits).length ≤ g.rootCount m * (2 ^ g.fineDepth f - 1) := by
  rw [g.forestSplits_length_sum hf hm bits]
  calc
    _ ≤ ∑ _q : Fin (g.rootCount m), (2 ^ g.fineDepth f - 1) :=
      Finset.sum_le_sum (fun _ _ => DyadicTree.prune_splits_le _ _ _ _)
    _ = _ := by simp

theorem forestLeaves_le (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) :
    (g.forestLeaves hf bits).length ≤ g.boundaryCount f m + g.rootCount m * 2 ^ g.fineDepth f := by
  rw [g.forestLeaves_length hf hm bits, g.initial_count_boundary_add_roots hf m]
  have hi := g.forestSplits_le hf hm bits
  have hp : 0 < (2 : ℕ) ^ g.fineDepth f := by positivity
  have he : g.rootCount m * 2 ^ g.fineDepth f =
      g.rootCount m * (2 ^ g.fineDepth f - 1) + g.rootCount m := by
    have hh : 2 ^ g.fineDepth f = (2 ^ g.fineDepth f - 1) + 1 := by omega
    calc
      _ = g.rootCount m * ((2 ^ g.fineDepth f - 1) + 1) := congrArg _ hh
      _ = _ := by ring
  omega

theorem forestNodes_le (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) :
    (g.forestNodes hf bits).length ≤ Fintype.card (g.PotentialAddress f m) := by
  rw [g.forestNodes_length hf hm bits, g.initial_count_boundary_add_roots hf m,
    g.potentialAddress_card]
  have hi := g.forestSplits_le hf hm bits
  have hp : 0 < (2 : ℕ) ^ g.fineDepth f := by positivity
  have he : g.rootCount m * (2 ^ (g.fineDepth f + 1) - 1) =
      2 * (g.rootCount m * (2 ^ g.fineDepth f - 1)) + g.rootCount m := by
    rw [pow_succ]
    have he' : 2 ^ g.fineDepth f * 2 - 1 = 2 * (2 ^ g.fineDepth f - 1) + 1 := by omega
    rw [he']
    ring
  omega

end SqrtDiffusion.Algorithm.ShiftedGrid
