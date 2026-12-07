import SqrtDiffusion.Algorithm.ForestSeeds

/-! # The explicit bounded pruned forest

Only finite coarse-address Boolean data chooses splits. The forest is mapped
from the exact initial partition order. Fine leaves read no rejection bit.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm

inductive TreeTraversal where
  | nodes | leaves | splits

namespace TreeTraversal

def raw (kind : TreeTraversal) : BinaryTree Unit → ℕ → ℕ → List (ℕ × ℕ) :=
  match kind with
  | .nodes => DyadicTree.nodes
  | .leaves => DyadicTree.leaves
  | .splits => DyadicTree.splits

theorem raw_subset_nodes (kind : TreeTraversal) (t : BinaryTree Unit) (n j : ℕ) :
    kind.raw t n j ⊆ DyadicTree.nodes t n j := by
  cases kind with
  | nodes => exact fun _ h => h
  | leaves => exact DyadicTree.leaves_subset_nodes t n j
  | splits => exact DyadicTree.splits_subset_nodes t n j

def boundary (kind : TreeTraversal) {α : Type*} (a : α) : List α :=
  match kind with
  | .nodes | .leaves => [a]
  | .splits => []

end TreeTraversal
namespace ShiftedGrid

abbrev RejectionChoice (g : ShiftedGrid) (f : ℝ) (m : ℕ) := g.CoarseAddress f m → Bool

def rejectionAt (g : ShiftedGrid) {f : ℝ} {m : ℕ} (bits : g.RejectionChoice f m)
    (q : Fin (g.rootCount m)) (n j : ℕ) : Bool :=
  if hn : n < g.fineDepth f then
    if hj : j < 2 ^ n then bits ⟨q, ⟨⟨n, hn⟩, ⟨j, hj⟩⟩⟩ else false
  else false

def rootShape (g : ShiftedGrid) {f : ℝ} {m : ℕ} (bits : g.RejectionChoice f m)
    (q : Fin (g.rootCount m)) : BinaryTree Unit :=
  DyadicTree.prune (g.rejectionAt bits q) (g.fineDepth f) 0 0

def seedShape (g : ShiftedGrid) {f : ℝ} {m : ℕ} (bits : g.RejectionChoice f m) :
    g.ForestSeed f m → BinaryTree Unit
  | .inl _ => .nil
  | .inr q => g.rootShape bits q

def stoppingForest (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) : List (g.ForestSeed f m × BinaryTree Unit) :=
  (g.forestSeeds hf m).map (fun s => (s, g.seedShape bits s))

theorem rootShape_height (g : ShiftedGrid) {f : ℝ} {m : ℕ} (bits : g.RejectionChoice f m)
    (q : Fin (g.rootCount m)) : (g.rootShape bits q).height ≤ g.fineDepth f :=
  DyadicTree.prune_height_le _ _ _ _

theorem rootShape_pair_bounds (g : ShiftedGrid) {f : ℝ} {m : ℕ} (bits : g.RejectionChoice f m)
    (q : Fin (g.rootCount m)) (kind : TreeTraversal) {p : ℕ × ℕ}
    (hp : p ∈ kind.raw (g.rootShape bits q) 0 0) : p.1 ≤ g.fineDepth f ∧ p.2 < 2 ^ p.1 := by
  have hn := kind.raw_subset_nodes _ _ _ hp
  have hd := (DyadicTree.nodes_depth_bounds _ _ _ hn).2
  have hh := g.rootShape_height bits q
  exact ⟨by omega, DyadicTree.nodes_index_bound _ _ _ (by simp) hn⟩

def rootLabel (g : ShiftedGrid) {f : ℝ} {m : ℕ} (bits : g.RejectionChoice f m)
    (q : Fin (g.rootCount m)) (kind : TreeTraversal)
    (p : {p // p ∈ kind.raw (g.rootShape bits q) 0 0}) : g.PotentialAddress f m :=
  .inr ⟨q, ⟨⟨p.val.1, by have := (g.rootShape_pair_bounds bits q kind p.property).1; omega⟩,
    ⟨p.val.2, (g.rootShape_pair_bounds bits q kind p.property).2⟩⟩⟩

def rootTraversal (g : ShiftedGrid) {f : ℝ} {m : ℕ} (bits : g.RejectionChoice f m)
    (q : Fin (g.rootCount m)) (kind : TreeTraversal) : List (g.PotentialAddress f m) :=
  (kind.raw (g.rootShape bits q) 0 0).attach.map (g.rootLabel bits q kind)

def seedTraversal (g : ShiftedGrid) {f : ℝ} {m : ℕ} (bits : g.RejectionChoice f m)
    (kind : TreeTraversal) : g.ForestSeed f m → List (g.PotentialAddress f m)
  | .inl j => kind.boundary (.inl j)
  | .inr q => g.rootTraversal bits q kind

def forestTraversal (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) : List (g.PotentialAddress f m) :=
  (g.forestSeeds hf m).flatMap (g.seedTraversal bits kind)

abbrev forestNodes (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) := g.forestTraversal hf bits .nodes
abbrev forestLeaves (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) := g.forestTraversal hf bits .leaves
abbrev forestSplits (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) := g.forestTraversal hf bits .splits

theorem rootTraversal_length (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (q : Fin (g.rootCount m)) (kind : TreeTraversal) :
    (g.rootTraversal bits q kind).length = (kind.raw (g.rootShape bits q) 0 0).length := by
  simp [rootTraversal]

theorem rootLabel_injective (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (q : Fin (g.rootCount m)) (kind : TreeTraversal) :
    Function.Injective (g.rootLabel bits q kind) := by
  intro p r h
  apply Subtype.ext
  have he := (Sum.inr.inj h)
  have hn := congrArg (fun z : g.RootAddress f m => z.2.1.val) he
  have hj := congrArg (fun z : g.RootAddress f m => z.2.2.val) he
  exact Prod.ext hn hj

theorem rootTraversal_view (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (q : Fin (g.rootCount m)) (kind : TreeTraversal) :
    (g.rootTraversal bits q kind).map g.intervalView =
      (kind.raw (g.rootShape bits q) 0 0).map
        (fun p => g.descendantView (g.rootIndex q) p.1 p.2) := by
  simp only [rootTraversal, List.map_map, Function.comp_def, rootLabel, intervalView,
    rootAddressView]
  exact List.attach_map_val (f := fun p : ℕ × ℕ => g.descendantView (g.rootIndex q) p.1 p.2)

theorem seedTraversal_seed (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (kind : TreeTraversal) (s : g.ForestSeed f m)
    {z : g.PotentialAddress f m} (hz : z ∈ g.seedTraversal bits kind s) :
    g.potentialSeed z = g.seedView s := by
  cases s with
  | inl j =>
    cases kind <;> simp only [seedTraversal, TreeTraversal.boundary,
      List.mem_singleton, List.not_mem_nil] at hz
    all_goals subst z; rfl
  | inr q =>
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hz
    rfl

theorem rootTraversal_nodes_nodup (g : ShiftedGrid) {f : ℝ} {m : ℕ}
    (bits : g.RejectionChoice f m) (q : Fin (g.rootCount m)) :
    (g.rootTraversal bits q .nodes).Nodup := by
  apply List.Nodup.map (g.rootLabel_injective bits q .nodes)
  exact (DyadicTree.nodes_nodup _ g (g.rootIndex q) 0 0).attach

theorem forestNodes_nodup (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (bits : g.RejectionChoice f m) : (g.forestNodes hf bits).Nodup := by
  classical
  unfold forestNodes forestTraversal
  apply List.nodup_flatMap.2
  constructor
  · intro s _
    cases s with
    | inl j => simp [seedTraversal, TreeTraversal.boundary]
    | inr q => exact g.rootTraversal_nodes_nodup bits q
  · apply (g.forestSeeds_nodup hf hm).imp
    intro s t hst
    apply List.disjoint_left.2
    intro z hzs hzt
    exact hst (g.seedView_injective hf hm
      ((g.seedTraversal_seed bits .nodes s hzs).symm.trans (g.seedTraversal_seed bits .nodes t hzt)))

end ShiftedGrid
end SqrtDiffusion.Algorithm
