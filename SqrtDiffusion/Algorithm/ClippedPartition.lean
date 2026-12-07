import SqrtDiffusion.Algorithm.ClippedIndices
import SqrtDiffusion.Algorithm.FinitePartition

/-! # The actual ordered same-grid clipped partition

The nodes use the original grid and are clipped only at the window endpoints.
The proved formula below identifies every cell with the predecessor's clipped
cell, with no substituted fine mesh and no zero-length boundary cell.
-/

noncomputable section
open Set
namespace SqrtDiffusion.Algorithm.ShiftedGrid

def clippedNode (g : ShiftedGrid) (j : ℕ) : ℝ :=
  min g.terminal (max g.origin (g.point 0 (g.firstClippedIndex + j)))

def clippedCell (g : ShiftedGrid) (k : ℤ) : InitialCell :=
  ⟨g.clippedLeft k, g.clippedRight k, .clippedGrid k⟩

def clippedPartition (g : ShiftedGrid) : List InitialCell :=
  cellsFromNodes g.clippedCount g.clippedNode (fun j => .clippedGrid (g.firstClippedIndex + j))

theorem clipped_enum_indices (g : ShiftedGrid) {j : ℕ} (hj : j < g.clippedCount) :
    g.firstClippedIndex ≤ g.firstClippedIndex + j ∧
      g.firstClippedIndex + j ≤ g.lastClippedIndex := by
  have := g.clippedCount_index_end
  have : (j : ℤ) < (g.clippedCount : ℤ) := by exact_mod_cast hj
  constructor <;> omega

theorem clippedNode_left (g : ShiftedGrid) {j : ℕ} (hj : j < g.clippedCount) :
    g.clippedNode j = g.clippedLeft (g.firstClippedIndex + j) := by
  have hr := (g.le_lastClippedIndex_iff _).1 (g.clipped_enum_indices hj).2
  exact min_eq_right (max_le g.origin_lt_terminal.le hr.le)

theorem clippedNode_right (g : ShiftedGrid) {j : ℕ} (hj : j < g.clippedCount) :
    g.clippedNode (j + 1) = g.clippedRight (g.firstClippedIndex + j) := by
  have hl := (g.firstClippedIndex_le_iff _).1 (g.clipped_enum_indices hj).1
  simp only [clippedNode, clippedRight, Nat.cast_add, Nat.cast_one, ← add_assoc]
  rw [max_eq_right hl.le]

theorem clippedNode_zero (g : ShiftedGrid) : g.clippedNode 0 = g.origin := by
  simp only [clippedNode, Nat.cast_zero, add_zero,
    max_eq_left g.firstClipped_point_le, min_eq_right g.origin_lt_terminal.le]

theorem clippedNode_end (g : ShiftedGrid) : g.clippedNode g.clippedCount = g.terminal := by
  simp only [clippedNode, g.clippedCount_index_end]
  exact min_eq_left (le_trans g.terminal_le_lastClipped_succ (le_max_right _ _))

theorem clippedNode_step (g : ShiftedGrid) {j : ℕ} (hj : j < g.clippedCount) :
    g.clippedNode j < g.clippedNode (j + 1) := by
  rw [g.clippedNode_left hj, g.clippedNode_right hj]
  exact ((g.allFineCell_iff_indices (show g.coarse < g.coarse + 1 by linarith) _).2
    (g.clipped_enum_indices hj)).2

theorem clippedPartition_chain (g : ShiftedGrid) :
    IntervalChain g.origin g.clippedPartition g.terminal := by
  have h := cellsFromNodes_chain g.clippedCount g.clippedNode
    (fun j => InitialOrigin.clippedGrid (g.firstClippedIndex + j))
    (fun _ hj => g.clippedNode_step hj)
  simpa only [clippedPartition, g.clippedNode_zero, g.clippedNode_end] using h

theorem clippedNode_interior (g : ShiftedGrid) {j : ℕ}
    (hj0 : 0 < j) (hj : j < g.clippedCount) :
    g.clippedNode j = g.point 0 (g.firstClippedIndex + j) ∧
      g.origin < g.point 0 (g.firstClippedIndex + j) ∧
      g.point 0 (g.firstClippedIndex + j) < g.terminal := by
  have hk : g.firstClippedIndex < g.firstClippedIndex + j := by omega
  have ha := (g.firstClippedIndex_le_iff _).1 (le_refl g.firstClippedIndex)
  have hl := lt_of_lt_of_le ha (g.point_succ_le_of_lt 0 hk)
  have hr := (g.le_lastClippedIndex_iff _).1 (g.clipped_enum_indices hj).2
  exact ⟨by simp only [clippedNode, max_eq_right hl.le, min_eq_right hr.le], hl, hr⟩

/-- The internal vertices are exactly the strictly interior original grid points. -/
theorem clippedPartition_internal_vertices (g : ShiftedGrid) (t : ℝ) :
    (∃ j : ℕ, 0 < j ∧ j < g.clippedCount ∧ t = g.clippedNode j) ↔
      ∃ k : ℤ, g.origin < g.point 0 k ∧ g.point 0 k < g.terminal ∧ t = g.point 0 k := by
  constructor
  · rintro ⟨j, hj0, hj, rfl⟩
    obtain ⟨he, hl, hr⟩ := g.clippedNode_interior hj0 hj
    exact ⟨_, hl, hr, he⟩
  · rintro ⟨k, hl, hr, rfl⟩
    have hk : g.firstClippedIndex ≤ k - 1 := by
      apply (g.firstClippedIndex_le_iff _).2
      simpa only [sub_add_cancel] using hl
    have hu := (g.le_lastClippedIndex_iff k).2 hr
    let j := (k - g.firstClippedIndex).toNat
    have hjcast : (j : ℤ) = k - g.firstClippedIndex := Int.toNat_of_nonneg (by omega)
    have hend := g.clippedCount_index_end
    have hj0 : 0 < j := by omega
    have hj : j < g.clippedCount := by omega
    have he : g.firstClippedIndex + (j : ℤ) = k := by omega
    exact ⟨j, hj0, hj, by rw [(g.clippedNode_interior hj0 hj).1, he]⟩

theorem clippedPartition_eq_ofFn (g : ShiftedGrid) :
    g.clippedPartition = List.ofFn (fun j : Fin g.clippedCount =>
      g.clippedCell (g.firstClippedIndex + j)) := by
  unfold clippedPartition cellsFromNodes
  congr 1
  funext j
  simp only [clippedCell, g.clippedNode_left j.isLt, g.clippedNode_right j.isLt]

theorem clippedPartition_mem_iff (g : ShiftedGrid) (s : InitialCell) :
    s ∈ g.clippedPartition ↔ ∃ k, g.firstClippedIndex ≤ k ∧ k ≤ g.lastClippedIndex ∧
      s = g.clippedCell k := by
  rw [g.clippedPartition_eq_ofFn]
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, (g.clipped_enum_indices j.isLt).1, (g.clipped_enum_indices j.isLt).2, rfl⟩
  · rintro ⟨k, hl, hu, rfl⟩
    let j := (k - g.firstClippedIndex).toNat
    have hjcast : (j : ℤ) = k - g.firstClippedIndex := Int.toNat_of_nonneg (by omega)
    have := g.clippedCount_index_end
    have hj : j < g.clippedCount := by omega
    have he : g.firstClippedIndex + (j : ℤ) = k := by omega
    exact ⟨⟨j, hj⟩, by simp only [he]⟩

theorem clippedPartition_allFine_iff (g : ShiftedGrid) {f : ℝ} (hf : g.coarse < f) (k : ℤ) :
    g.clippedCell k ∈ g.clippedPartition ↔ g.allFineCell f k := by
  rw [g.clippedPartition_mem_iff, g.allFineCell_iff_indices hf]
  constructor
  · rintro ⟨j, hl, hu, he⟩
    have hk : k = j := InitialOrigin.clippedGrid.inj (congrArg InitialCell.origin he)
    simpa only [hk] using And.intro hl hu
  · rintro ⟨hl, hu⟩
    exact ⟨k, hl, hu, rfl⟩

theorem clippedPartition_length (g : ShiftedGrid) :
    g.clippedPartition.length = g.clippedCount := cellsFromNodes_length _ _ _

theorem clippedPartition_nonempty (g : ShiftedGrid) : g.clippedPartition ≠ [] :=
  g.clippedPartition_chain.nonempty_of_lt g.origin_lt_terminal

theorem clippedPartition_member_bounds (g : ShiftedGrid) {s : InitialCell}
    (hs : s ∈ g.clippedPartition) :
    g.origin ≤ s.left ∧ s.left < s.right ∧ s.right ≤ g.terminal :=
  g.clippedPartition_chain.member_bounds hs

theorem clippedPartition_closed_cover (g : ShiftedGrid) (t : ℝ) :
    (∃ s ∈ g.clippedPartition, t ∈ s.closed) ↔ t ∈ Icc g.origin g.terminal :=
  g.clippedPartition_chain.closed_cover g.clippedPartition_nonempty t

theorem clippedPartition_halfOpen_unique (g : ShiftedGrid) {t : ℝ}
    (ht : t ∈ Ico g.origin g.terminal) :
    ∃! s, s ∈ g.clippedPartition ∧ t ∈ s.halfOpen := by
  obtain ⟨s, hs, hts⟩ := (g.clippedPartition_chain.halfOpen_cover t).2 ht
  exact ⟨s, ⟨hs, hts⟩, fun v hv => g.clippedPartition_chain.halfOpen_unique hv.1 hs hv.2 hts⟩

theorem clippedPartition_interiors_disjoint (g : ShiftedGrid) {s v : InitialCell}
    (hs : s ∈ g.clippedPartition) (hv : v ∈ g.clippedPartition) (hne : s ≠ v) :
    Disjoint s.interior v.interior := g.clippedPartition_chain.interiors_disjoint hs hv hne

theorem clippedPartition_member_length (g : ShiftedGrid) {s : InitialCell}
    (hs : s ∈ g.clippedPartition) : 0 < s.length ∧ s.length ≤ g.coarse := by
  obtain ⟨k, hl, hu, rfl⟩ := (g.clippedPartition_mem_iff s).1 hs
  have h := g.allFineCell_geometry ((g.allFineCell_iff_indices
    (show g.coarse < g.coarse + 1 by linarith) k).2 ⟨hl, hu⟩)
  exact ⟨h.2.2.1, h.2.2.2.1⟩

theorem clippedPartition_no_root (g : ShiftedGrid) {s : InitialCell}
    (hs : s ∈ g.clippedPartition) (k : ℤ) : s.origin ≠ .root k := by
  obtain ⟨j, _, _, rfl⟩ := (g.clippedPartition_mem_iff s).1 hs
  simp [clippedCell]

/-- Every cell strictly between the first and last has the full coarse length. -/
theorem clippedCell_full_interior (g : ShiftedGrid) {k : ℤ}
    (hl : g.firstClippedIndex < k) (hr : k < g.lastClippedIndex) :
    (g.clippedCell k).length = g.coarse := by
  have ha := (g.firstClippedIndex_le_iff _).1 (le_refl g.firstClippedIndex)
  have hb := (g.le_lastClippedIndex_iff _).1 (le_refl g.lastClippedIndex)
  have hleft := lt_of_lt_of_le ha (g.point_succ_le_of_lt 0 hl)
  have hright := lt_of_le_of_lt (g.point_succ_le_of_lt 0 hr) hb
  change min g.terminal (g.point 0 (k + 1)) - max g.origin (g.point 0 k) = g.coarse
  rw [max_eq_right hleft.le, min_eq_right hright.le, point_succ_index, mesh_zero]
  ring

/-- A shortened member is one of the endpoint cells; a one-cell list is counted once. -/
theorem clippedPartition_shortened_only_ends (g : ShiftedGrid) {s : InitialCell}
    (hs : s ∈ g.clippedPartition) (hshort : s.length < g.coarse) :
    s = g.clippedCell g.firstClippedIndex ∨ s = g.clippedCell g.lastClippedIndex := by
  obtain ⟨k, hl, hr, rfl⟩ := (g.clippedPartition_mem_iff s).1 hs
  by_cases he : k = g.firstClippedIndex
  · exact Or.inl (congrArg g.clippedCell he)
  · by_cases he' : k = g.lastClippedIndex
    · exact Or.inr (congrArg g.clippedCell he')
    · have := g.clippedCell_full_interior (lt_of_le_of_ne hl (Ne.symm he))
        (lt_of_le_of_ne hr he')
      exact False.elim (by linarith)

theorem clippedPartition_shortened_count_le_two (g : ShiftedGrid) :
    (g.clippedPartition.filter (fun s => decide (s.length < g.coarse))).length ≤ 2 := by
  classical
  have hn := g.clippedPartition_chain.nodup.filter
    (fun s => decide (s.length < g.coarse))
  have hs : g.clippedPartition.filter (fun s => decide (s.length < g.coarse)) ⊆
      [g.clippedCell g.firstClippedIndex, g.clippedCell g.lastClippedIndex] := by
    intro s hs
    obtain ⟨hm, hp⟩ := List.mem_filter.1 hs
    have he := g.clippedPartition_shortened_only_ends hm (of_decide_eq_true hp)
    simpa only [List.mem_cons, List.mem_nil_iff, or_false] using he
  simpa only [List.length_cons, List.length_nil] using hn.length_le_of_subset hs

theorem clippedNode_of_shift_zero (g : ShiftedGrid) (hx : g.shift = 0) (j : ℕ) :
    g.clippedNode j = min g.terminal (g.origin + j * g.coarse) := by
  have hj : (0 : ℝ) ≤ j * g.coarse := mul_nonneg (Nat.cast_nonneg _) g.coarse_pos.le
  simp only [clippedNode, firstClippedIndex, hx, neg_zero, zero_div, Int.floor_zero,
    zero_add, point_eq, mesh_zero, Int.cast_natCast, add_zero]
  rw [max_eq_right (by linarith)]

theorem clippedNode_of_shift_coarse (g : ShiftedGrid) (hx : g.shift = g.coarse) (j : ℕ) :
    g.clippedNode j = min g.terminal (g.origin + j * g.coarse) := by
  have hi : g.firstClippedIndex = -1 := by
    norm_num [firstClippedIndex, hx, ne_of_gt g.coarse_pos]
  have he : g.point 0 (g.firstClippedIndex + j) = g.origin + j * g.coarse := by
    simp only [hi, point_eq, mesh_zero, hx, Int.cast_add, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    ring
  have hj : (0 : ℝ) ≤ j * g.coarse := mul_nonneg (Nat.cast_nonneg _) g.coarse_pos.le
  simp only [clippedNode, he, max_eq_right (by linarith : g.origin ≤ g.origin + j * g.coarse)]

/-- The endpoint shifts yield exactly the same ordered geometric cells.
Their provenance indices differ by one, as required by the original grid. -/
theorem clippedPartition_endpoint_shift_geometry (g h : ShiftedGrid)
    (ha : g.origin = h.origin) (hb : g.terminal = h.terminal) (hc : g.coarse = h.coarse)
    (hg : g.shift = 0) (hh : h.shift = h.coarse) :
    g.clippedPartition.map (fun s => (s.left, s.right)) =
      h.clippedPartition.map (fun s => (s.left, s.right)) := by
  simp only [clippedPartition, cellsFromNodes, List.map_ofFn,
    g.clippedCount_of_shift_zero hg, h.clippedCount_of_shift_coarse hh, ha, hb, hc]
  congr 1
  funext j
  simp only [Function.comp_apply, g.clippedNode_of_shift_zero hg,
    h.clippedNode_of_shift_coarse hh, ha, hb, hc, Fin.val_cast]

end SqrtDiffusion.Algorithm.ShiftedGrid
