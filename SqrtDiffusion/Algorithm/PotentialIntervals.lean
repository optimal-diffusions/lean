import SqrtDiffusion.Algorithm.DyadicDepth

/-! # The explicit finite potential interval carrier

Initial non-root pieces are retained once. Each original root contributes every
address through the least fine depth. The address, not its inherited root tag
in the interval view, is refined-node provenance.
-/

noncomputable section
open Set
namespace SqrtDiffusion.Algorithm

def InitialOrigin.isRoot : InitialOrigin → Bool
  | .root _ => true
  | _ => false

theorem InitialOrigin.not_isRoot_iff (o : InitialOrigin) :
    (!o.isRoot) = true ↔ ∀ k, o ≠ .root k := by
  cases o <;> simp [InitialOrigin.isRoot]

namespace ShiftedGrid

def boundaryCells (g : ShiftedGrid) (f : ℝ) (m : ℕ) : List InitialCell :=
  (g.rootPartition f m).filter (fun s => !s.origin.isRoot)

def boundaryCount (g : ShiftedGrid) (f : ℝ) (m : ℕ) : ℕ := (g.boundaryCells f m).length

theorem boundaryCells_mem_iff (g : ShiftedGrid) (f : ℝ) (m : ℕ) (s : InitialCell) :
    s ∈ g.boundaryCells f m ↔ s ∈ g.rootPartition f m ∧ ∀ k, s.origin ≠ .root k := by
  simp only [boundaryCells, List.mem_filter, InitialOrigin.not_isRoot_iff]

theorem boundaryCells_nodup (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    (g.boundaryCells f m).Nodup :=
  (g.rootPartition_chain hf hm).nodup.filter _

theorem boundaryCells_fine (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    {s : InitialCell} (hs : s ∈ g.boundaryCells f m) : 0 < s.length ∧ s.length ≤ f := by
  obtain ⟨hm', hn⟩ := (g.boundaryCells_mem_iff f m s).1 hs
  exact g.rootPartition_nonroot_length hf hm hm' hn

private theorem fineStrip_filter_boundary {u v f : ℝ} (hf : 0 < f)
    (tag : ℕ → InitialOrigin) (htag : ∀ j, (!(tag j).isRoot) = true) :
    (fineStrip u v f tag).filter (fun s => !s.origin.isRoot) = fineStrip u v f tag := by
  apply List.filter_eq_self.2
  intro s hs
  obtain ⟨j, _, rfl⟩ := (fineStrip_mem_iff hf tag s).1 hs
  exact htag j

theorem boundaryCells_of_roots (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) :
    g.boundaryCells f m = fineStrip g.origin (g.point 0 g.firstRootIndex) f .initialStrip ++
      fineStrip (g.point 0 (g.lastRootIndex m + 1)) g.terminal f .terminalStrip := by
  have hr : (g.rootCells m).filter (fun s => !s.origin.isRoot) = [] := by
    apply List.filter_eq_nil_iff.2
    intro s hs
    obtain ⟨k, _, rfl⟩ := (g.rootCells_mem_iff h s).1 hs
    simp [rootCell, InitialOrigin.isRoot]
  simp only [boundaryCells, rootPartition, ite_eq_left h, List.filter_append, hr,
    fineStrip_filter_boundary hf .initialStrip (by intro j; rfl),
    fineStrip_filter_boundary hf .terminalStrip (by intro j; rfl), List.append_nil]

theorem boundaryCells_of_no_roots (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (h : g.lastRootIndex m < g.firstRootIndex) :
    g.boundaryCells f m = fineStrip g.origin g.terminal f .wholeWindowStrip := by
  simp only [boundaryCells, rootPartition, ite_eq_right (not_le_of_gt h),
    fineStrip_filter_boundary hf .wholeWindowStrip (by intro j; rfl)]

theorem boundaryCount_of_roots (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) : g.boundaryCount f m =
      ⌈g.initialStripLength / f⌉₊ + ⌈g.terminalStripLength m / f⌉₊ := by
  simp only [boundaryCount, g.boundaryCells_of_roots hf h, List.length_append,
    fineStrip_length, stripCount, initialStripLength, terminalStripLength]

theorem boundaryCount_of_no_roots (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (h : g.lastRootIndex m < g.firstRootIndex) :
    g.boundaryCount f m = ⌈(g.terminal - g.origin) / f⌉₊ := by
  simp only [boundaryCount, g.boundaryCells_of_no_roots hf h, fineStrip_length, stripCount]

theorem initial_count_boundary_add_roots (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) (m : ℕ) :
    (g.rootPartition f m).length = g.boundaryCount f m + g.rootCount m := by
  by_cases h : g.firstRootIndex ≤ g.lastRootIndex m
  · rw [g.rootPartition_length_of_roots f h, g.boundaryCount_of_roots hf h]
    omega
  · have hn := lt_of_not_ge h
    rw [g.rootPartition_length_of_no_roots f hn, g.boundaryCount_of_no_roots hf hn,
      g.rootCount_zero hn, Nat.add_zero]

theorem boundaryCount_lt (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    (g.boundaryCount f m : ℝ) < ((m : ℝ) + 1) * g.coarse / f + 2 := by
  by_cases h : g.firstRootIndex ≤ g.lastRootIndex m
  · rw [g.boundaryCount_of_roots hf h, Nat.cast_add]
    have ha := Nat.ceil_lt_add_one (div_nonneg g.initialStripLength_bounds.1 hf.le)
    have hb := Nat.ceil_lt_add_one (div_nonneg (g.terminalStripLength_nonneg hm) hf.le)
    have hs := div_lt_div_of_pos_right (g.combinedStripLength_lt m) hf
    rw [add_div] at hs
    linarith
  · rw [g.boundaryCount_of_no_roots hf (lt_of_not_ge h)]
    have ha := Nat.ceil_lt_add_one (div_nonneg (sub_pos.2 g.origin_lt_terminal).le hf.le)
    have hb := div_lt_div_of_pos_right (g.no_roots_window_lt (lt_of_not_ge h)) hf
    linarith

abbrev RootAddress (g : ShiftedGrid) (f : ℝ) (m : ℕ) :=
  Fin (g.rootCount m) × (Σ n : Fin (g.fineDepth f + 1), Fin (2 ^ n.val))

abbrev CoarseAddress (g : ShiftedGrid) (f : ℝ) (m : ℕ) :=
  Fin (g.rootCount m) × (Σ n : Fin (g.fineDepth f), Fin (2 ^ n.val))

abbrev PotentialAddress (g : ShiftedGrid) (f : ℝ) (m : ℕ) :=
  Fin (g.boundaryCount f m) ⊕ g.RootAddress f m

def rootIndex (g : ShiftedGrid) {m : ℕ} (q : Fin (g.rootCount m)) : ℤ :=
  g.firstRootIndex + q.val

theorem rootIndex_isRoot (g : ShiftedGrid) {m : ℕ} (q : Fin (g.rootCount m)) :
    g.isRoot m (g.rootIndex q) := by
  have h : g.firstRootIndex ≤ g.lastRootIndex m := by
    by_contra hn
    have he := g.rootCount_zero (lt_of_not_ge hn)
    have := q.isLt
    omega
  have he := g.rootCount_index_end h
  have hq : (q.val : ℤ) < (g.rootCount m : ℤ) := by exact_mod_cast q.isLt
  apply (g.isRoot_iff_indices m _).2
  dsimp [rootIndex]
  constructor <;> omega

theorem rootIndex_injective (g : ShiftedGrid) (m : ℕ) : Function.Injective (@rootIndex g m) := by
  intro q r h
  apply Fin.ext
  dsimp [rootIndex] at h
  exact_mod_cast (add_left_cancel h)

def descendantView (g : ShiftedGrid) (k : ℤ) (n j : ℕ) : InitialCell :=
  ⟨g.descendantStart k n j, g.descendantStart k n j + g.mesh n, .root k⟩

def rootAddressView (g : ShiftedGrid) {f : ℝ} {m : ℕ} (z : g.RootAddress f m) : InitialCell :=
  g.descendantView (g.rootIndex z.1) z.2.1.val z.2.2.val

def intervalView (g : ShiftedGrid) {f : ℝ} {m : ℕ} : g.PotentialAddress f m → InitialCell
  | .inl j => (g.boundaryCells f m).get j
  | .inr z => g.rootAddressView z

theorem descendantView_length (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    (g.descendantView k n j).length = g.mesh n := by
  dsimp [descendantView, InitialCell.length]
  ring

theorem descendantView_zero (g : ShiftedGrid) (k : ℤ) :
    g.descendantView k 0 0 = g.rootCell k := by
  simp only [descendantView, descendantStart, Nat.cast_zero, zero_mul, add_zero,
    rootCell, point_succ_index, mesh_zero]

end ShiftedGrid
end SqrtDiffusion.Algorithm
