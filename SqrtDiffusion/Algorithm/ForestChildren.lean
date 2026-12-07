import SqrtDiffusion.Algorithm.ForestChoices
import SqrtDiffusion.Algorithm.PotentialAncestry

/-! # Prescribed children, final fine leaves, and sibling geometry -/

noncomputable section
open Set
namespace SqrtDiffusion.Algorithm.ShiftedGrid

def coarseLeft (g : ShiftedGrid) {f : ℝ} {m : ℕ} (a : g.CoarseAddress f m) :
    g.PotentialAddress f m :=
  .inr ⟨a.1, ⟨⟨a.2.1.val + 1, by have := a.2.1.isLt; omega⟩,
    ⟨2 * a.2.2.val, by rw [pow_succ]; have := a.2.2.isLt; omega⟩⟩⟩

def coarseRight (g : ShiftedGrid) {f : ℝ} {m : ℕ} (a : g.CoarseAddress f m) :
    g.PotentialAddress f m :=
  .inr ⟨a.1, ⟨⟨a.2.1.val + 1, by have := a.2.1.isLt; omega⟩,
    ⟨2 * a.2.2.val + 1, by rw [pow_succ]; have := a.2.2.isLt; omega⟩⟩⟩

theorem coarseLeft_view (g : ShiftedGrid) {f : ℝ} {m : ℕ} (a : g.CoarseAddress f m) :
    g.intervalView (g.coarseLeft a) = (g.intervalView (g.coarseInclusion a)).bisectLeft :=
  (g.descendantView_bisectLeft _ _ _).symm

theorem coarseRight_view (g : ShiftedGrid) {f : ℝ} {m : ℕ} (a : g.CoarseAddress f m) :
    g.intervalView (g.coarseRight a) = (g.intervalView (g.coarseInclusion a)).bisectRight :=
  (g.descendantView_bisectRight _ _ _).symm

theorem coarseChildren_chain (g : ShiftedGrid) {f : ℝ} {m : ℕ} (a : g.CoarseAddress f m) :
    IntervalChain (g.intervalView (g.coarseInclusion a)).left
      [g.intervalView (g.coarseLeft a), g.intervalView (g.coarseRight a)]
      (g.intervalView (g.coarseInclusion a)).right :=
  g.descendantView_children_chain _ _ _

theorem coarseChildren_disjoint (g : ShiftedGrid) {f : ℝ} {m : ℕ} (a : g.CoarseAddress f m) :
    Disjoint (g.intervalView (g.coarseLeft a)).interior (g.intervalView (g.coarseRight a)).interior := by
  have hmid := (g.descendantView_children_endpoints (g.rootIndex a.1) a.2.1.val a.2.2.val).2.1
  rw [Set.disjoint_left]
  intro t ht hu
  have hl : t < (g.descendantView (g.rootIndex a.1) (a.2.1.val + 1) (2 * a.2.2.val)).right := ht.2
  have hr : (g.descendantView (g.rootIndex a.1) (a.2.1.val + 1) (2 * a.2.2.val + 1)).left < t := hu.1
  rw [hmid] at hl
  exact (not_lt_of_ge hr.le) hl

theorem finalChildren_lengths (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (a : g.CoarseAddress f m) (ha : a.2.1.val + 1 = g.fineDepth f) :
    f / 2 < (g.intervalView (g.coarseLeft a)).length ∧
      (g.intervalView (g.coarseLeft a)).length ≤ f ∧
      f / 2 < (g.intervalView (g.coarseRight a)).length ∧
      (g.intervalView (g.coarseRight a)).length ≤ f := by
  have hh := g.final_fine_mesh_bounds hf (by omega : 0 < g.fineDepth f)
  simp only [intervalView, coarseLeft, coarseRight, rootAddressView, g.descendantView_length, ha]
  exact ⟨hh.1, hh.2, hh.1, hh.2⟩

theorem forestSplit_children (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) {z : g.PotentialAddress f m}
    (hz : z ∈ g.forestSplits hf bits) : ∃ a : g.CoarseAddress f m,
      g.coarseInclusion a = z ∧ bits a = true ∧
      g.coarseLeft a ∈ g.forestNodes hf bits ∧ g.coarseRight a ∈ g.forestNodes hf bits := by
  obtain ⟨s, hs, hz⟩ := List.mem_flatMap.1 hz
  cases s with
  | inl j => simp [seedTraversal, TreeTraversal.boundary] at hz
  | inr q =>
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hz
    have hp := DyadicTree.prune_split_property (g.rejectionAt bits q) (g.fineDepth f) 0 0 p.property
    have hn : p.val.1 < g.fineDepth f := by simpa using hp.1
    have hj := (g.rootShape_pair_bounds bits q .splits p.property).2
    let a : g.CoarseAddress f m := ⟨q, ⟨⟨p.val.1, hn⟩, ⟨p.val.2, hj⟩⟩⟩
    have hchild := DyadicTree.split_children_mem_nodes (g.rootShape bits q) 0 0 p.property
    refine ⟨a, rfl, ?_, ?_, ?_⟩
    · simpa only [rejectionAt, dite_eq_left hn, dite_eq_left hj] using hp.2
    · apply List.mem_flatMap.2
      refine ⟨.inr q, hs, ?_⟩
      exact List.mem_map.2 ⟨⟨_, hchild.1⟩, List.mem_attach _ _, rfl⟩
    · apply List.mem_flatMap.2
      refine ⟨.inr q, hs, ?_⟩
      exact List.mem_map.2 ⟨⟨_, hchild.2⟩, List.mem_attach _ _, rfl⟩

/-- A fine generated address cannot be an internal split. -/
theorem fine_not_split (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) {z : g.PotentialAddress f m}
    (hz : (g.intervalView z).length ≤ f) : z ∉ g.forestSplits hf bits := by
  intro hs
  exact (not_lt_of_ge hz) (g.forestSplit_property hf bits hs).1

/-- A child interior really overlaps its parent; the full potential family is not a partition. -/
theorem descendant_parent_left_overlap (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    ¬Disjoint (g.descendantView k n j).interior
      (g.descendantView k (n + 1) (2 * j)).interior := by
  rw [Set.not_disjoint_iff]
  refine ⟨g.descendantStart k n j + g.mesh n / 4, ?_, ?_⟩
  · simp only [InitialCell.interior, descendantView, Set.mem_Ioo]
    constructor <;> linarith [g.mesh_pos n]
  · simp only [InitialCell.interior, descendantView, g.descendantStart_left_child,
      g.mesh_succ, Set.mem_Ioo]
    constructor <;> linarith [g.mesh_pos n]

end SqrtDiffusion.Algorithm.ShiftedGrid
