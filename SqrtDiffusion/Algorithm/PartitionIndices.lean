import SqrtDiffusion.Algorithm.ShiftedGrid

/-! # Exact integer indices for the initial partition

The entire integer range is retained, including index -1 at the upper endpoint
of the allowed shift. No root-existence premise is built into the grid.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

def firstRootIndex (g : ShiftedGrid) : ℤ := ⌈-g.shift / g.coarse⌉
def lastRootIndex (g : ShiftedGrid) (m : ℕ) : ℤ :=
  ⌊(g.terminal - g.origin - g.shift - (m : ℝ) * g.coarse) / g.coarse⌋
def rootCount (g : ShiftedGrid) (m : ℕ) : ℕ :=
  (g.lastRootIndex m - g.firstRootIndex + 1).toNat

def initialStripLength (g : ShiftedGrid) : ℝ := g.point 0 g.firstRootIndex - g.origin
def terminalStripLength (g : ShiftedGrid) (m : ℕ) : ℝ :=
  g.terminal - g.point 0 (g.lastRootIndex m + 1)

theorem firstRootIndex_le_iff (g : ShiftedGrid) (k : ℤ) :
    g.firstRootIndex ≤ k ↔ g.origin ≤ g.point 0 k := by
  rw [firstRootIndex, Int.ceil_le, div_le_iff₀ g.coarse_pos]
  rw [point_eq, mesh_zero]
  constructor <;> intro h <;> linarith

theorem le_lastRootIndex_iff (g : ShiftedGrid) (m : ℕ) (k : ℤ) :
    k ≤ g.lastRootIndex m ↔ g.point 0 k + (m : ℝ) * g.coarse ≤ g.terminal := by
  rw [lastRootIndex, Int.le_floor, le_div_iff₀ g.coarse_pos]
  rw [point_eq, mesh_zero]
  constructor <;> intro h <;> linarith

theorem isRoot_iff_indices (g : ShiftedGrid) (m : ℕ) (k : ℤ) :
    g.isRoot m k ↔ g.firstRootIndex ≤ k ∧ k ≤ g.lastRootIndex m := by
  rw [firstRootIndex_le_iff, le_lastRootIndex_iff]
  rfl

theorem roots_exist_iff (g : ShiftedGrid) (m : ℕ) :
    (∃ k, g.isRoot m k) ↔ g.firstRootIndex ≤ g.lastRootIndex m := by
  constructor
  · rintro ⟨k, hk⟩
    exact le_trans ((g.isRoot_iff_indices m k).1 hk).1
      ((g.isRoot_iff_indices m k).1 hk).2
  · intro h
    exact ⟨g.firstRootIndex, (g.isRoot_iff_indices m _).2 ⟨le_rfl, h⟩⟩

theorem initialStripLength_bounds (g : ShiftedGrid) :
    0 ≤ g.initialStripLength ∧ g.initialStripLength < g.coarse := by
  have hlo := (g.firstRootIndex_le_iff g.firstRootIndex).1 le_rfl
  have hhi := Int.ceil_lt_add_one (-g.shift / g.coarse)
  have hm := (lt_div_iff₀ g.coarse_pos).1
    (show (g.firstRootIndex : ℝ) - 1 < -g.shift / g.coarse by
      dsimp [firstRootIndex]; linarith)
  simp only [point_eq, mesh_zero] at hlo
  simp only [initialStripLength, point_eq, mesh_zero]
  constructor <;> nlinarith

theorem firstRootIndex_of_shift_lt (g : ShiftedGrid) (hx : g.shift < g.coarse) :
    g.firstRootIndex = 0 := by
  apply le_antisymm
  · rw [firstRootIndex, Int.ceil_nonpos]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 g.shift_nonneg) g.coarse_pos.le
  · rw [firstRootIndex, Int.le_ceil_iff]
    norm_num only [Int.cast_zero, zero_sub]
    apply (lt_div_iff₀ g.coarse_pos).2
    nlinarith

theorem firstRootIndex_of_shift_eq (g : ShiftedGrid) (hx : g.shift = g.coarse) :
    g.firstRootIndex = -1 := by
  norm_num [firstRootIndex, hx, ne_of_gt g.coarse_pos]

theorem roots_exist_iff_length (g : ShiftedGrid) (m : ℕ) :
    (∃ k, g.isRoot m k) ↔
      g.initialStripLength + (m : ℝ) * g.coarse ≤ g.terminal - g.origin := by
  rw [g.roots_exist_iff, g.le_lastRootIndex_iff]
  unfold initialStripLength
  constructor <;> intro h <;> linarith

theorem terminalStripLength_bounds (g : ShiftedGrid) (m : ℕ) :
    ((m : ℝ) - 1) * g.coarse ≤ g.terminalStripLength m ∧
      g.terminalStripLength m < (m : ℝ) * g.coarse := by
  have hlo := (g.le_lastRootIndex_iff m (g.lastRootIndex m)).1 le_rfl
  have hhi := Int.lt_floor_add_one
    ((g.terminal - g.origin - g.shift - (m : ℝ) * g.coarse) / g.coarse)
  have hm := (div_lt_iff₀ g.coarse_pos).1 hhi
  simp only [point_eq, mesh_zero] at hlo
  simp only [terminalStripLength, point_eq, mesh_zero, Int.cast_add, Int.cast_one]
  change _ < ((g.lastRootIndex m : ℝ) + 1) * g.coarse at hm
  constructor <;> nlinarith

theorem terminalStripLength_nonneg (g : ShiftedGrid) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ g.terminalStripLength m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := (g.terminalStripLength_bounds m).1
  nlinarith [g.coarse_pos]

theorem combinedStripLength_lt (g : ShiftedGrid) (m : ℕ) :
    g.initialStripLength + g.terminalStripLength m < ((m : ℝ) + 1) * g.coarse := by
  linarith [(g.initialStripLength_bounds).2, (g.terminalStripLength_bounds m).2]

theorem no_roots_window_lt (g : ShiftedGrid) {m : ℕ}
    (h : g.lastRootIndex m < g.firstRootIndex) :
    g.terminal - g.origin < ((m : ℝ) + 1) * g.coarse := by
  have hn : ¬ ∃ k, g.isRoot m k := by rw [g.roots_exist_iff]; omega
  rw [g.roots_exist_iff_length] at hn
  have hb := g.initialStripLength_bounds.2
  nlinarith

theorem rootCount_cast (g : ShiftedGrid) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) :
    (g.rootCount m : ℝ) = (g.lastRootIndex m : ℝ) - (g.firstRootIndex : ℝ) + 1 := by
  have he : (g.rootCount m : ℤ) = g.lastRootIndex m - g.firstRootIndex + 1 :=
    Int.toNat_of_nonneg (by omega)
  exact_mod_cast he

theorem rootCount_pos (g : ShiftedGrid) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) : 0 < g.rootCount m := by
  unfold rootCount
  omega

theorem rootCount_zero (g : ShiftedGrid) {m : ℕ}
    (h : g.lastRootIndex m < g.firstRootIndex) : g.rootCount m = 0 := by
  unfold rootCount
  omega

theorem rootCount_index_end (g : ShiftedGrid) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) :
    g.firstRootIndex + (g.rootCount m : ℤ) = g.lastRootIndex m + 1 := by
  have he : (g.rootCount m : ℤ) = g.lastRootIndex m - g.firstRootIndex + 1 :=
    Int.toNat_of_nonneg (by omega)
  omega

theorem rootCount_span (g : ShiftedGrid) {m : ℕ}
    (h : g.firstRootIndex ≤ g.lastRootIndex m) :
    (g.rootCount m : ℝ) * g.coarse + g.initialStripLength + g.terminalStripLength m =
      g.terminal - g.origin := by
  rw [g.rootCount_cast h]
  simp only [initialStripLength, terminalStripLength, point_eq, mesh_zero,
    Int.cast_add, Int.cast_one]
  ring

theorem rootCount_le_window (g : ShiftedGrid) {m : ℕ} (hm : 1 ≤ m) :
    (g.rootCount m : ℝ) ≤ (g.terminal - g.origin) / g.coarse := by
  apply (le_div_iff₀ g.coarse_pos).2
  by_cases h : g.firstRootIndex ≤ g.lastRootIndex m
  · linarith [g.rootCount_span h, g.initialStripLength_bounds.1,
      g.terminalStripLength_nonneg hm]
  · rw [g.rootCount_zero (lt_of_not_ge h), Nat.cast_zero, zero_mul]
    exact (sub_pos.2 g.origin_lt_terminal).le

end SqrtDiffusion.Algorithm.ShiftedGrid
