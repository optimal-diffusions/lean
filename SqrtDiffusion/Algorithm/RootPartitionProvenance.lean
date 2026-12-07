import SqrtDiffusion.Algorithm.RootPartition

/-! # Exact root/strip provenance of the constructed partition -/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

def rootCell (g : ShiftedGrid) (k : ℤ) : InitialCell :=
  ⟨g.point 0 k, g.point 0 (k + 1), .root k⟩

theorem rootCells_mem_iff (g : ShiftedGrid) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) (s : InitialCell) :
    s ∈ g.rootCells m ↔ ∃ k, g.isRoot m k ∧ s = g.rootCell k := by
  unfold rootCells cellsFromNodes
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨g.firstRootIndex + j, ?_, ?_⟩
    · apply (g.isRoot_iff_indices m _).2
      have hc := g.rootCount_index_end h
      have hj : (j.val : ℤ) < (g.rootCount m : ℤ) := by exact_mod_cast j.isLt
      have hz : (0 : ℤ) ≤ j.val := Int.natCast_nonneg _
      constructor <;> omega
    · simp only [rootCell, Nat.cast_add, Nat.cast_one, ← add_assoc]
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hl, hu⟩ := (g.isRoot_iff_indices m k).1 hk
    let j : ℕ := (k - g.firstRootIndex).toNat
    have hjcast : (j : ℤ) = k - g.firstRootIndex := Int.toNat_of_nonneg (by omega)
    have hc := g.rootCount_index_end h
    have hj : j < g.rootCount m := by omega
    have he : g.firstRootIndex + (j : ℤ) = k := by omega
    refine ⟨⟨j, hj⟩, ?_⟩
    simp only [rootCell, Nat.cast_add, Nat.cast_one, ← add_assoc, he]

theorem rootCell_mem_rootCells_iff (g : ShiftedGrid) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) (k : ℤ) :
    g.rootCell k ∈ g.rootCells m ↔ g.isRoot m k := by
  rw [g.rootCells_mem_iff h]
  constructor
  · rintro ⟨j, hj, he⟩
    have hk : k = j := InitialOrigin.root.inj (congrArg InitialCell.origin he)
    simpa only [hk] using hj
  · intro hk
    exact ⟨k, hk, rfl⟩

theorem rootCell_not_mem_fineStrip {u v f : ℝ} (hf : 0 < f)
    (tag : ℕ → InitialOrigin) (htag : ∀ j k, tag j ≠ .root k)
    (g : ShiftedGrid) (k : ℤ) : g.rootCell k ∉ fineStrip u v f tag := by
  intro hs
  obtain ⟨j, _, he⟩ := (fineStrip_mem_iff hf tag _).1 hs
  exact htag j k (congrArg InitialCell.origin he).symm

theorem rootPartition_root_iff (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    (m : ℕ) (k : ℤ) : g.rootCell k ∈ g.rootPartition f m ↔ g.isRoot m k := by
  unfold rootPartition
  split_ifs with h
  · have hi := rootCell_not_mem_fineStrip (u := g.origin)
      (v := g.point 0 g.firstRootIndex) hf .initialStrip (by intro j k; simp) g k
    have ht := rootCell_not_mem_fineStrip (u := g.point 0 (g.lastRootIndex m + 1))
      (v := g.terminal) hf .terminalStrip (by intro j k; simp) g k
    simp only [List.mem_append, hi, ht, false_or, or_false, g.rootCell_mem_rootCells_iff h]
  · have hw := rootCell_not_mem_fineStrip (u := g.origin) (v := g.terminal)
      hf .wholeWindowStrip (by intro j k; simp) g k
    have hn : ¬ g.isRoot m k := by rw [g.isRoot_iff_indices]; omega
    simp only [hw, hn]

theorem rootCell_length (g : ShiftedGrid) (k : ℤ) : (g.rootCell k).length = g.coarse := by
  simp only [rootCell, InitialCell.length, point_succ_index, mesh_zero]
  ring

theorem rootPartition_nonroot_length (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (hm : 1 ≤ m) {s : InitialCell} (hs : s ∈ g.rootPartition f m)
    (hn : ∀ k, s.origin ≠ .root k) : 0 < s.length ∧ s.length ≤ f := by
  unfold rootPartition at hs
  split_ifs at hs with h
  · rcases List.mem_append.1 hs with h | h
    · rcases List.mem_append.1 h with hi | hr
      · exact fineStrip_member_length ((g.firstRootIndex_le_iff _).1 le_rfl) hf .initialStrip hi
      · obtain ⟨k, _, he⟩ := (g.rootCells_mem_iff ‹_› s).1 hr
        exact False.elim (hn k (congrArg InitialCell.origin he))
    · have hb := g.terminalStripLength_nonneg hm
      have hr : g.point 0 (g.lastRootIndex m + 1) ≤ g.terminal := by
        unfold terminalStripLength at hb
        linarith
      exact fineStrip_member_length hr hf .terminalStrip h
  · exact fineStrip_member_length g.origin_lt_terminal.le hf .wholeWindowStrip hs

theorem rootPartition_length_le_max (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (hm : 1 ≤ m) {s : InitialCell} (hs : s ∈ g.rootPartition f m) :
    s.length ≤ max g.coarse f := by
  unfold rootPartition at hs
  split_ifs at hs with h
  · rcases List.mem_append.1 hs with hx | ht
    · rcases List.mem_append.1 hx with hi | hr
      · exact le_trans (fineStrip_member_length
          ((g.firstRootIndex_le_iff _).1 le_rfl) hf .initialStrip hi).2 (le_max_right _ _)
      · obtain ⟨k, _, rfl⟩ := (g.rootCells_mem_iff h s).1 hr
        rw [g.rootCell_length]
        exact le_max_left _ _
    · have hb := g.terminalStripLength_nonneg hm
      have hr : g.point 0 (g.lastRootIndex m + 1) ≤ g.terminal := by
        unfold terminalStripLength at hb
        linarith
      exact le_trans (fineStrip_member_length hr hf .terminalStrip ht).2 (le_max_right _ _)
  · exact le_trans (fineStrip_member_length g.origin_lt_terminal.le hf .wholeWindowStrip hs).2
      (le_max_right _ _)

/-- Exhaustive endpoint-and-tag classification, including all non-root pieces. -/
theorem rootPartition_mem_iff_of_roots (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (h : g.firstRootIndex ≤ g.lastRootIndex m) (s : InitialCell) :
    s ∈ g.rootPartition f m ↔
      (∃ j < stripCount g.origin (g.point 0 g.firstRootIndex) f,
        s = ⟨g.origin + j * f,
          min (g.point 0 g.firstRootIndex) (g.origin + (j + 1 : ℕ) * f), .initialStrip j⟩) ∨
      (∃ k, g.isRoot m k ∧ s = g.rootCell k) ∨
      (∃ j < stripCount (g.point 0 (g.lastRootIndex m + 1)) g.terminal f,
        s = ⟨g.point 0 (g.lastRootIndex m + 1) + j * f,
          min g.terminal (g.point 0 (g.lastRootIndex m + 1) + (j + 1 : ℕ) * f),
          .terminalStrip j⟩) := by
  simp only [rootPartition, ite_eq_left h, List.mem_append,
    fineStrip_mem_iff hf, g.rootCells_mem_iff h, or_assoc]

theorem rootPartition_mem_iff_of_no_roots (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (h : g.lastRootIndex m < g.firstRootIndex) (s : InitialCell) :
    s ∈ g.rootPartition f m ↔
      ∃ j < stripCount g.origin g.terminal f,
        s = ⟨g.origin + j * f, min g.terminal (g.origin + (j + 1 : ℕ) * f),
          .wholeWindowStrip j⟩ := by
  simp only [rootPartition, ite_eq_right (not_le_of_gt h), fineStrip_mem_iff hf]

end SqrtDiffusion.Algorithm.ShiftedGrid
