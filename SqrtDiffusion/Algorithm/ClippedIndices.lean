import SqrtDiffusion.Algorithm.PartitionIndices

/-! # Finite integer enumeration of the same-grid clipped cells -/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

def firstClippedIndex (g : ShiftedGrid) : ℤ := ⌊-g.shift / g.coarse⌋
def lastClippedIndex (g : ShiftedGrid) : ℤ :=
  ⌈(g.terminal - g.origin - g.shift) / g.coarse⌉ - 1
def clippedCount (g : ShiftedGrid) : ℕ :=
  (⌈(g.terminal - g.origin - g.shift) / g.coarse⌉ - g.firstClippedIndex).toNat

theorem firstClippedIndex_le_iff (g : ShiftedGrid) (k : ℤ) :
    g.firstClippedIndex ≤ k ↔ g.origin < g.point 0 (k + 1) := by
  rw [firstClippedIndex, Int.floor_le_iff, div_lt_iff₀ g.coarse_pos]
  simp only [point_eq, mesh_zero, Int.cast_add, Int.cast_one]
  constructor <;> intro h <;> nlinarith

theorem le_lastClippedIndex_iff (g : ShiftedGrid) (k : ℤ) :
    k ≤ g.lastClippedIndex ↔ g.point 0 k < g.terminal := by
  have he : k ≤ g.lastClippedIndex ↔
      k < ⌈(g.terminal - g.origin - g.shift) / g.coarse⌉ := by
    unfold lastClippedIndex
    omega
  rw [he, Int.lt_ceil, lt_div_iff₀ g.coarse_pos]
  simp only [point_eq, mesh_zero]
  constructor <;> intro h <;> linarith

theorem firstClipped_point_le (g : ShiftedGrid) :
    g.point 0 g.firstClippedIndex ≤ g.origin := by
  have h := (le_div_iff₀ g.coarse_pos).1 (Int.floor_le (-g.shift / g.coarse))
  simp only [point_eq, mesh_zero, firstClippedIndex]
  linarith

theorem firstClipped_le_last (g : ShiftedGrid) :
    g.firstClippedIndex ≤ g.lastClippedIndex :=
  (g.le_lastClippedIndex_iff _).2 (lt_of_le_of_lt g.firstClipped_point_le g.origin_lt_terminal)

theorem terminal_le_lastClipped_succ (g : ShiftedGrid) :
    g.terminal ≤ g.point 0 (g.lastClippedIndex + 1) := by
  have h := (div_le_iff₀ g.coarse_pos).1
    (Int.le_ceil ((g.terminal - g.origin - g.shift) / g.coarse))
  simp only [lastClippedIndex, sub_add_cancel, point_eq, mesh_zero]
  linarith

theorem allFineCell_iff_indices (g : ShiftedGrid) {f : ℝ} (hf : g.coarse < f) (k : ℤ) :
    g.allFineCell f k ↔ g.firstClippedIndex ≤ k ∧ k ≤ g.lastClippedIndex := by
  rw [firstClippedIndex_le_iff, le_lastClippedIndex_iff]
  constructor
  · intro h
    have hl := lt_of_le_of_lt (le_max_left g.origin (g.point 0 k)) h.2
    have hr := lt_of_lt_of_le h.2 (min_le_left g.terminal (g.point 0 (k + 1)))
    exact ⟨lt_of_lt_of_le hl (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hr⟩
  · rintro ⟨hl, hr⟩
    refine ⟨hf, ?_⟩
    change max _ _ < min _ _
    exact max_lt (lt_min g.origin_lt_terminal hl) (lt_min hr (g.point_lt_succ 0 k))

theorem clippedCount_pos (g : ShiftedGrid) : 0 < g.clippedCount := by
  have h := g.firstClipped_le_last
  unfold clippedCount lastClippedIndex at *
  omega

theorem clippedCount_index_end (g : ShiftedGrid) :
    g.firstClippedIndex + (g.clippedCount : ℤ) = g.lastClippedIndex + 1 := by
  have h := g.firstClipped_le_last
  have he : (g.clippedCount : ℤ) =
      ⌈(g.terminal - g.origin - g.shift) / g.coarse⌉ - g.firstClippedIndex :=
    Int.toNat_of_nonneg (by unfold lastClippedIndex at h; omega)
  unfold lastClippedIndex
  omega

theorem clippedCount_cast (g : ShiftedGrid) :
    (g.clippedCount : ℝ) = (g.lastClippedIndex : ℝ) - (g.firstClippedIndex : ℝ) + 1 := by
  have he := g.clippedCount_index_end
  have hr : (g.firstClippedIndex : ℝ) + (g.clippedCount : ℝ) =
      (g.lastClippedIndex : ℝ) + 1 := by exact_mod_cast he
  linarith

theorem clippedCount_eq_ceil_fract (g : ShiftedGrid) :
    g.clippedCount = ⌈(g.terminal - g.origin) / g.coarse +
      Int.fract (-g.shift / g.coarse)⌉₊ := by
  unfold clippedCount firstClippedIndex
  rw [← Int.ceil_sub_intCast, Int.ceil_toNat]
  congr 1
  rw [Int.fract]
  ring

theorem clippedCount_bounds (g : ShiftedGrid) :
    ⌈(g.terminal - g.origin) / g.coarse⌉₊ ≤ g.clippedCount ∧
      g.clippedCount ≤ ⌈(g.terminal - g.origin) / g.coarse⌉₊ + 1 := by
  rw [g.clippedCount_eq_ceil_fract]
  have hd := div_pos (sub_pos.2 g.origin_lt_terminal) g.coarse_pos
  constructor
  · apply Nat.ceil_mono
    exact le_add_of_nonneg_right (Int.fract_nonneg _)
  · rw [← Nat.ceil_add_one hd.le]
    apply Nat.ceil_mono
    linarith [Int.fract_lt_one (-g.shift / g.coarse)]

theorem clippedCount_lt (g : ShiftedGrid) :
    (g.clippedCount : ℝ) < (g.terminal - g.origin) / g.coarse + 2 := by
  rw [g.clippedCount_eq_ceil_fract]
  have hd := div_pos (sub_pos.2 g.origin_lt_terminal) g.coarse_pos
  have hc := Nat.ceil_lt_add_one (add_nonneg hd.le (Int.fract_nonneg (-g.shift / g.coarse)))
  linarith [Int.fract_lt_one (-g.shift / g.coarse)]

theorem clippedCount_of_shift_zero (g : ShiftedGrid) (hx : g.shift = 0) :
    g.clippedCount = ⌈(g.terminal - g.origin) / g.coarse⌉₊ := by
  rw [g.clippedCount_eq_ceil_fract, hx]
  simp

theorem clippedCount_of_shift_coarse (g : ShiftedGrid) (hx : g.shift = g.coarse) :
    g.clippedCount = ⌈(g.terminal - g.origin) / g.coarse⌉₊ := by
  rw [g.clippedCount_eq_ceil_fract, hx]
  norm_num [ne_of_gt g.coarse_pos]

end SqrtDiffusion.Algorithm.ShiftedGrid
