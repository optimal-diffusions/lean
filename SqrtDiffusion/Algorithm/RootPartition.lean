import SqrtDiffusion.Algorithm.PartitionIndices
import SqrtDiffusion.Algorithm.FineStrip

/-! # The initial partition in the root branch

Every qualifying root is retained, in integer order. Fine strips are constructed
explicitly at each end. If there are no roots, one whole-window fine strip is
used instead; no default first/last root enters the partition.
-/

noncomputable section
open Set
namespace SqrtDiffusion.Algorithm.ShiftedGrid

def rootCells (g : ShiftedGrid) (m : ℕ) : List InitialCell :=
  cellsFromNodes (g.rootCount m) (fun j => g.point 0 (g.firstRootIndex + (j : ℤ)))
    (fun j => .root (g.firstRootIndex + j))

def rootPartition (g : ShiftedGrid) (f : ℝ) (m : ℕ) : List InitialCell :=
  if g.firstRootIndex ≤ g.lastRootIndex m then
    fineStrip g.origin (g.point 0 g.firstRootIndex) f .initialStrip ++
      g.rootCells m ++
      fineStrip (g.point 0 (g.lastRootIndex m + 1)) g.terminal f .terminalStrip
  else
    fineStrip g.origin g.terminal f .wholeWindowStrip

def combinedBoundaryLength (g : ShiftedGrid) (m : ℕ) : ℝ :=
  if g.firstRootIndex ≤ g.lastRootIndex m then
    g.initialStripLength + g.terminalStripLength m
  else g.terminal - g.origin

theorem rootCells_length (g : ShiftedGrid) (m : ℕ) :
    (g.rootCells m).length = g.rootCount m := cellsFromNodes_length _ _ _

theorem rootCells_chain (g : ShiftedGrid) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) :
    IntervalChain (g.point 0 g.firstRootIndex) (g.rootCells m)
      (g.point 0 (g.lastRootIndex m + 1)) := by
  have hc := cellsFromNodes_chain (g.rootCount m)
    (fun j => g.point 0 (g.firstRootIndex + (j : ℤ)))
    (fun j => InitialOrigin.root (g.firstRootIndex + j)) (by
      intro j _
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact g.point_lt_succ 0 _)
  simpa only [rootCells, Nat.cast_zero, add_zero, g.rootCount_index_end h] using hc

theorem rootPartition_chain (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    IntervalChain g.origin (g.rootPartition f m) g.terminal := by
  unfold rootPartition
  split_ifs with h
  · have hl : g.origin ≤ g.point 0 g.firstRootIndex :=
      (g.firstRootIndex_le_iff _).1 le_rfl
    have hr : g.point 0 (g.lastRootIndex m + 1) ≤ g.terminal := by
      have := g.terminalStripLength_nonneg hm
      unfold terminalStripLength at this
      linarith
    exact ((fineStrip_chain hl hf .initialStrip).append (g.rootCells_chain h)).append
      (fineStrip_chain hr hf .terminalStrip)
  · exact fineStrip_chain g.origin_lt_terminal.le hf .wholeWindowStrip

theorem rootPartition_nonempty (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    g.rootPartition f m ≠ [] :=
  (g.rootPartition_chain hf hm).nonempty_of_lt g.origin_lt_terminal

theorem rootPartition_member_bounds (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) {s : InitialCell} (hs : s ∈ g.rootPartition f m) :
    g.origin ≤ s.left ∧ s.left < s.right ∧ s.right ≤ g.terminal :=
  (g.rootPartition_chain hf hm).member_bounds hs

theorem rootPartition_closed_cover (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (t : ℝ) :
    (∃ s ∈ g.rootPartition f m, t ∈ s.closed) ↔ t ∈ Icc g.origin g.terminal :=
  (g.rootPartition_chain hf hm).closed_cover (g.rootPartition_nonempty hf hm) t

theorem rootPartition_halfOpen_unique (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Ico g.origin g.terminal) :
    ∃! s, s ∈ g.rootPartition f m ∧ t ∈ s.halfOpen := by
  have hc := g.rootPartition_chain hf hm
  obtain ⟨s, hs, hts⟩ := (hc.halfOpen_cover t).2 ht
  exact ⟨s, ⟨hs, hts⟩, fun v hv => hc.halfOpen_unique hv.1 hs hv.2 hts⟩

theorem rootPartition_interiors_disjoint (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) {s v : InitialCell} (hs : s ∈ g.rootPartition f m)
    (hv : v ∈ g.rootPartition f m) (hne : s ≠ v) : Disjoint s.interior v.interior :=
  (g.rootPartition_chain hf hm).interiors_disjoint hs hv hne

theorem rootPartition_length_of_roots (g : ShiftedGrid) (f : ℝ) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) :
    (g.rootPartition f m).length = g.rootCount m +
      ⌈g.initialStripLength / f⌉₊ + ⌈g.terminalStripLength m / f⌉₊ := by
  simp only [rootPartition, ite_eq_left h, List.length_append, fineStrip_length,
    rootCells_length, stripCount, initialStripLength, terminalStripLength]
  omega

theorem rootPartition_length_of_no_roots (g : ShiftedGrid) (f : ℝ) {m : ℕ}
    (h : g.lastRootIndex m < g.firstRootIndex) :
    (g.rootPartition f m).length = ⌈(g.terminal - g.origin) / f⌉₊ := by
  simp only [rootPartition, ite_eq_right (not_le_of_gt h), fineStrip_length, stripCount]

theorem combinedBoundaryLength_bounds (g : ShiftedGrid) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ g.combinedBoundaryLength m ∧
      g.combinedBoundaryLength m < ((m : ℝ) + 1) * g.coarse := by
  unfold combinedBoundaryLength
  split_ifs with h
  · exact ⟨add_nonneg g.initialStripLength_bounds.1 (g.terminalStripLength_nonneg hm),
      g.combinedStripLength_lt m⟩
  · exact ⟨(sub_pos.2 g.origin_lt_terminal).le, g.no_roots_window_lt (lt_of_not_ge h)⟩

theorem rootPartition_count_lt_of_no_roots (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (h : g.lastRootIndex m < g.firstRootIndex) :
    ((g.rootPartition f m).length : ℝ) < ((m : ℝ) + 1) * g.coarse / f + 1 := by
  rw [g.rootPartition_length_of_no_roots f h]
  have hc := Nat.ceil_lt_add_one (div_nonneg (sub_pos.2 g.origin_lt_terminal).le hf.le)
  have hb := div_lt_div_of_pos_right (g.no_roots_window_lt h) hf
  linarith

theorem rootPartition_count_lt (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) :
    ((g.rootPartition f m).length : ℝ) <
      (g.terminal - g.origin) / g.coarse + ((m : ℝ) + 1) * g.coarse / f + 2 := by
  by_cases h : g.firstRootIndex ≤ g.lastRootIndex m
  · rw [g.rootPartition_length_of_roots f h, Nat.cast_add, Nat.cast_add]
    have ha := Nat.ceil_lt_add_one (div_nonneg g.initialStripLength_bounds.1 hf.le)
    have hb := Nat.ceil_lt_add_one (div_nonneg (g.terminalStripLength_nonneg hm) hf.le)
    have hs := div_lt_div_of_pos_right (g.combinedStripLength_lt m) hf
    rw [add_div] at hs
    linarith [g.rootCount_le_window hm]
  · have hn := g.rootPartition_count_lt_of_no_roots hf (lt_of_not_ge h)
    have hp := div_pos (sub_pos.2 g.origin_lt_terminal) g.coarse_pos
    linarith

end SqrtDiffusion.Algorithm.ShiftedGrid
