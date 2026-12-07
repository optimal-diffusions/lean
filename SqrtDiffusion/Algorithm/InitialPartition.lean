import SqrtDiffusion.Algorithm.RootPartitionProvenance
import SqrtDiffusion.Algorithm.ClippedPartition
import SqrtDiffusion.Parameters.ScheduleScaleBounds
import SqrtDiffusion.Algorithm.PartitionGeometry

/-! # Source-facing exact and retained-reference initial partitions

The constructors consume the actual schedules and the same original shift.
Their validity and provenance are proved below, never accepted as inputs.
These are finite initial partitions, not adaptive trees or completed samplers.
-/

noncomputable section
open Set
namespace SqrtDiffusion.Algorithm

namespace ShiftedGrid

/-- Equality of scales selects the root branch, exactly as in the source. -/
def referencePartition (g : ShiftedGrid) (f : ℝ) : List InitialCell :=
  if f ≤ g.coarse then g.rootPartition f 6 else g.clippedPartition

theorem referencePartition_of_le (g : ShiftedGrid) {f : ℝ} (hf : f ≤ g.coarse) :
    g.referencePartition f = g.rootPartition f 6 := ite_eq_left hf

theorem referencePartition_of_lt (g : ShiftedGrid) {f : ℝ} (hf : g.coarse < f) :
    g.referencePartition f = g.clippedPartition := ite_eq_right (not_le_of_gt hf)

theorem referencePartition_chain (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) :
    IntervalChain g.origin (g.referencePartition f) g.terminal := by
  unfold referencePartition
  split_ifs
  · exact g.rootPartition_chain hf (by decide)
  · exact g.clippedPartition_chain

theorem referencePartition_root_iff (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) (k : ℤ) :
    g.rootCell k ∈ g.referencePartition f ↔ g.referenceRoot f k := by
  unfold referencePartition
  split_ifs with h
  · rw [g.rootPartition_root_iff hf]
    simp only [referenceRoot, h, true_and, Nat.cast_ofNat]
  · have hn : g.rootCell k ∉ g.clippedPartition := by
      intro hs
      exact g.clippedPartition_no_root hs k rfl
    simp only [hn, referenceRoot, h, false_and]

theorem referencePartition_length_le_coarse (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {s : InitialCell} (hs : s ∈ g.referencePartition f) : s.length ≤ g.coarse := by
  unfold referencePartition at hs
  split_ifs at hs with h
  · simpa only [max_eq_left h] using g.rootPartition_length_le_max hf (by decide) hs
  · exact (g.clippedPartition_member_length hs).2

end ShiftedGrid

variable {c : Parameters.Constants} {data : Parameters.ProblemData}

/-- The direct schedule uses margin three and its actual squared fine scale. -/
def exactInitialPartition (s : Parameters.ExactSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) : List InitialCell :=
  (exactGrid s x hx0 hx1).rootPartition s.hF 3

/-- The retained schedule uses margin six or the original clipped coarse grid. -/
def referenceInitialPartition (s : Parameters.ReferenceSchedule c data) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC) : List InitialCell :=
  (referenceGrid s x hx0 hx1).referencePartition s.hF

section Exact
variable (s : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC)

theorem exactInitialPartition_chain :
    IntervalChain s.common.uMin (exactInitialPartition s x hx0 hx1) s.common.uMax :=
  (exactGrid s x hx0 hx1).rootPartition_chain s.hF_pos (by decide)

theorem exactInitialPartition_nonempty : exactInitialPartition s x hx0 hx1 ≠ [] :=
  (exactInitialPartition_chain s x hx0 hx1).nonempty_of_lt s.common.uMin_lt_uMax

theorem exactInitialPartition_member_bounds {v : InitialCell}
    (hv : v ∈ exactInitialPartition s x hx0 hx1) :
    s.common.uMin ≤ v.left ∧ v.left < v.right ∧ v.right ≤ s.common.uMax :=
  (exactInitialPartition_chain s x hx0 hx1).member_bounds hv

theorem exactInitialPartition_closed_cover (t : ℝ) :
    (∃ v ∈ exactInitialPartition s x hx0 hx1, t ∈ v.closed) ↔
      t ∈ Icc s.common.uMin s.common.uMax :=
  (exactInitialPartition_chain s x hx0 hx1).closed_cover
    (exactInitialPartition_nonempty s x hx0 hx1) t

theorem exactInitialPartition_halfOpen_unique {t : ℝ}
    (ht : t ∈ Ico s.common.uMin s.common.uMax) :
    ∃! v, v ∈ exactInitialPartition s x hx0 hx1 ∧ t ∈ v.halfOpen :=
  (exactGrid s x hx0 hx1).rootPartition_halfOpen_unique s.hF_pos (by decide) ht

theorem exactInitialPartition_interiors_disjoint {v w : InitialCell}
    (hv : v ∈ exactInitialPartition s x hx0 hx1)
    (hw : w ∈ exactInitialPartition s x hx0 hx1) (hne : v ≠ w) :
    Disjoint v.interior w.interior :=
  (exactInitialPartition_chain s x hx0 hx1).interiors_disjoint hv hw hne

theorem exactInitialPartition_root_iff (k : ℤ) :
    (exactGrid s x hx0 hx1).rootCell k ∈ exactInitialPartition s x hx0 hx1 ↔
      (exactGrid s x hx0 hx1).exactRoot k :=
  (exactGrid s x hx0 hx1).rootPartition_root_iff s.hF_pos 3 k

theorem exactInitialPartition_boundary_lt :
    (exactGrid s x hx0 hx1).combinedBoundaryLength 3 < 4 * s.hC := by
  simpa only [Nat.cast_ofNat, exactGrid, show (3 : ℝ) + 1 = 4 by norm_num] using
    ((exactGrid s x hx0 hx1).combinedBoundaryLength_bounds (by decide : 1 ≤ 3)).2

theorem exactInitialPartition_length_le_coarse {v : InitialCell}
    (hv : v ∈ exactInitialPartition s x hx0 hx1) : v.length ≤ s.hC := by
  have h := (exactGrid s x hx0 hx1).rootPartition_length_le_max s.hF_pos (by decide) hv
  simpa only [exactGrid, max_eq_left s.hF_lt_hC.le] using h

theorem exactInitialPartition_nonroot_length {v : InitialCell}
    (hv : v ∈ exactInitialPartition s x hx0 hx1) (hn : ∀ k, v.origin ≠ .root k) :
    0 < v.length ∧ v.length ≤ s.hF :=
  (exactGrid s x hx0 hx1).rootPartition_nonroot_length s.hF_pos (by decide) hv hn

theorem exactInitialPartition_count_of_roots
    (h : (exactGrid s x hx0 hx1).firstRootIndex ≤ (exactGrid s x hx0 hx1).lastRootIndex 3) :
    (exactInitialPartition s x hx0 hx1).length = (exactGrid s x hx0 hx1).rootCount 3 +
      ⌈(exactGrid s x hx0 hx1).initialStripLength / s.hF⌉₊ +
      ⌈(exactGrid s x hx0 hx1).terminalStripLength 3 / s.hF⌉₊ :=
  (exactGrid s x hx0 hx1).rootPartition_length_of_roots s.hF h

theorem exactInitialPartition_count_of_no_roots
    (h : (exactGrid s x hx0 hx1).lastRootIndex 3 < (exactGrid s x hx0 hx1).firstRootIndex) :
    (exactInitialPartition s x hx0 hx1).length =
      ⌈(s.common.uMax - s.common.uMin) / s.hF⌉₊ :=
  (exactGrid s x hx0 hx1).rootPartition_length_of_no_roots s.hF h

theorem exactInitialPartition_count_lt :
    ((exactInitialPartition s x hx0 hx1).length : ℝ) <
      (s.common.uMax - s.common.uMin) / s.hC + 4 * s.hC / s.hF + 2 := by
  simpa only [Nat.cast_ofNat, exactGrid, exactInitialPartition, show (3 : ℝ) + 1 = 4 by norm_num] using
    (exactGrid s x hx0 hx1).rootPartition_count_lt s.hF_pos (by decide : 1 ≤ 3)

end Exact

section Reference
variable (s : Parameters.ReferenceSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ s.hC)

theorem referenceInitialPartition_chain :
    IntervalChain s.common.uMin (referenceInitialPartition s x hx0 hx1) s.common.uMax :=
  (referenceGrid s x hx0 hx1).referencePartition_chain s.hF_pos

theorem referenceInitialPartition_nonempty : referenceInitialPartition s x hx0 hx1 ≠ [] :=
  (referenceInitialPartition_chain s x hx0 hx1).nonempty_of_lt s.common.uMin_lt_uMax

theorem referenceInitialPartition_member_bounds {v : InitialCell}
    (hv : v ∈ referenceInitialPartition s x hx0 hx1) :
    s.common.uMin ≤ v.left ∧ v.left < v.right ∧ v.right ≤ s.common.uMax :=
  (referenceInitialPartition_chain s x hx0 hx1).member_bounds hv

theorem referenceInitialPartition_closed_cover (t : ℝ) :
    (∃ v ∈ referenceInitialPartition s x hx0 hx1, t ∈ v.closed) ↔
      t ∈ Icc s.common.uMin s.common.uMax :=
  (referenceInitialPartition_chain s x hx0 hx1).closed_cover
    (referenceInitialPartition_nonempty s x hx0 hx1) t

theorem referenceInitialPartition_halfOpen_unique {t : ℝ}
    (ht : t ∈ Ico s.common.uMin s.common.uMax) :
    ∃! v, v ∈ referenceInitialPartition s x hx0 hx1 ∧ t ∈ v.halfOpen := by
  have hc := referenceInitialPartition_chain s x hx0 hx1
  obtain ⟨v, hv, htv⟩ := (hc.halfOpen_cover t).2 ht
  exact ⟨v, ⟨hv, htv⟩, fun w hw => hc.halfOpen_unique hw.1 hv hw.2 htv⟩

theorem referenceInitialPartition_interiors_disjoint {v w : InitialCell}
    (hv : v ∈ referenceInitialPartition s x hx0 hx1)
    (hw : w ∈ referenceInitialPartition s x hx0 hx1) (hne : v ≠ w) :
    Disjoint v.interior w.interior :=
  (referenceInitialPartition_chain s x hx0 hx1).interiors_disjoint hv hw hne

theorem referenceInitialPartition_root_iff (k : ℤ) :
    (referenceGrid s x hx0 hx1).rootCell k ∈ referenceInitialPartition s x hx0 hx1 ↔
      (referenceGrid s x hx0 hx1).referenceRoot s.hF k :=
  (referenceGrid s x hx0 hx1).referencePartition_root_iff s.hF_pos k

theorem referenceInitialPartition_length_le_coarse {v : InitialCell}
    (hv : v ∈ referenceInitialPartition s x hx0 hx1) : v.length ≤ s.hC :=
  (referenceGrid s x hx0 hx1).referencePartition_length_le_coarse s.hF_pos hv

theorem referenceInitialPartition_of_le (hf : s.hF ≤ s.hC) :
    referenceInitialPartition s x hx0 hx1 = (referenceGrid s x hx0 hx1).rootPartition s.hF 6 :=
  (referenceGrid s x hx0 hx1).referencePartition_of_le hf

theorem referenceInitialPartition_of_lt (hf : s.hC < s.hF) :
    referenceInitialPartition s x hx0 hx1 = (referenceGrid s x hx0 hx1).clippedPartition :=
  (referenceGrid s x hx0 hx1).referencePartition_of_lt hf

theorem referenceInitialPartition_boundary_lt (_hf : s.hF ≤ s.hC) :
    (referenceGrid s x hx0 hx1).combinedBoundaryLength 6 < 7 * s.hC := by
  simpa only [Nat.cast_ofNat, referenceGrid, show (6 : ℝ) + 1 = 7 by norm_num] using
    ((referenceGrid s x hx0 hx1).combinedBoundaryLength_bounds (by decide : 1 ≤ 6)).2

theorem referenceInitialPartition_clipped_iff (hf : s.hC < s.hF) (k : ℤ) :
    (referenceGrid s x hx0 hx1).clippedCell k ∈ referenceInitialPartition s x hx0 hx1 ↔
      (referenceGrid s x hx0 hx1).allFineCell s.hF k := by
  rw [referenceInitialPartition_of_lt s x hx0 hx1 hf]
  exact (referenceGrid s x hx0 hx1).clippedPartition_allFine_iff hf k

theorem referenceInitialPartition_allFine_length (hf : s.hC < s.hF) {v : InitialCell}
    (hv : v ∈ referenceInitialPartition s x hx0 hx1) :
    0 < v.length ∧ v.length ≤ s.hC ∧ v.length < s.hF := by
  rw [referenceInitialPartition_of_lt s x hx0 hx1 hf] at hv
  have h := (referenceGrid s x hx0 hx1).clippedPartition_member_length hv
  exact ⟨h.1, h.2, lt_of_le_of_lt h.2 hf⟩

theorem referenceInitialPartition_root_count_lt (hf : s.hF ≤ s.hC) :
    ((referenceInitialPartition s x hx0 hx1).length : ℝ) <
      (s.common.uMax - s.common.uMin) / s.hC + 7 * s.hC / s.hF + 2 := by
  rw [referenceInitialPartition_of_le s x hx0 hx1 hf]
  simpa only [Nat.cast_ofNat, referenceGrid, show (6 : ℝ) + 1 = 7 by norm_num] using
    (referenceGrid s x hx0 hx1).rootPartition_count_lt s.hF_pos (by decide : 1 ≤ 6)

theorem referenceInitialPartition_clipped_count (hf : s.hC < s.hF) :
    (referenceInitialPartition s x hx0 hx1).length = (referenceGrid s x hx0 hx1).clippedCount := by
  rw [referenceInitialPartition_of_lt s x hx0 hx1 hf,
    (referenceGrid s x hx0 hx1).clippedPartition_length]

theorem referenceInitialPartition_clipped_count_bounds (hf : s.hC < s.hF) :
    ⌈(s.common.uMax - s.common.uMin) / s.hC⌉₊ ≤ (referenceInitialPartition s x hx0 hx1).length ∧
      (referenceInitialPartition s x hx0 hx1).length ≤
        ⌈(s.common.uMax - s.common.uMin) / s.hC⌉₊ + 1 := by
  rw [referenceInitialPartition_clipped_count s x hx0 hx1 hf]
  exact (referenceGrid s x hx0 hx1).clippedCount_bounds

theorem referenceInitialPartition_count_of_roots (hf : s.hF ≤ s.hC)
    (h : (referenceGrid s x hx0 hx1).firstRootIndex ≤
      (referenceGrid s x hx0 hx1).lastRootIndex 6) :
    (referenceInitialPartition s x hx0 hx1).length = (referenceGrid s x hx0 hx1).rootCount 6 +
      ⌈(referenceGrid s x hx0 hx1).initialStripLength / s.hF⌉₊ +
      ⌈(referenceGrid s x hx0 hx1).terminalStripLength 6 / s.hF⌉₊ := by
  rw [referenceInitialPartition_of_le s x hx0 hx1 hf]
  exact (referenceGrid s x hx0 hx1).rootPartition_length_of_roots s.hF h

theorem referenceInitialPartition_count_of_no_roots (hf : s.hF ≤ s.hC)
    (h : (referenceGrid s x hx0 hx1).lastRootIndex 6 <
      (referenceGrid s x hx0 hx1).firstRootIndex) :
    (referenceInitialPartition s x hx0 hx1).length =
      ⌈(s.common.uMax - s.common.uMin) / s.hF⌉₊ := by
  rw [referenceInitialPartition_of_le s x hx0 hx1 hf]
  exact (referenceGrid s x hx0 hx1).rootPartition_length_of_no_roots s.hF h

theorem referenceInitialPartition_nonroot_length (hf : s.hF ≤ s.hC) {v : InitialCell}
    (hv : v ∈ referenceInitialPartition s x hx0 hx1) (hn : ∀ k, v.origin ≠ .root k) :
    0 < v.length ∧ v.length ≤ s.hF := by
  rw [referenceInitialPartition_of_le s x hx0 hx1 hf] at hv
  exact (referenceGrid s x hx0 hx1).rootPartition_nonroot_length s.hF_pos (by decide) hv hn

theorem referenceInitialPartition_root_lookahead {k : ℤ}
    (hk : (referenceGrid s x hx0 hx1).rootCell k ∈ referenceInitialPartition s x hx0 hx1) :
    (referenceGrid s x hx0 hx1).point 0 k + 6 * s.hC ≤ s.common.uMax ∧
      (referenceGrid s x hx0 hx1).point 0 (k + 1) + 5 * s.hC ≤ s.common.uMax := by
  have h := (referenceInitialPartition_root_iff s x hx0 hx1 k).1 hk
  have hb := h.2.2
  change (referenceGrid s x hx0 hx1).point 0 k + 6 * s.hC ≤ s.common.uMax at hb
  refine ⟨hb, ?_⟩
  rw [ShiftedGrid.point_succ_index, ShiftedGrid.mesh_zero]
  change (referenceGrid s x hx0 hx1).point 0 k + s.hC + 5 * s.hC ≤ s.common.uMax
  linarith

theorem referenceInitialPartition_clipped_count_lt (hf : s.hC < s.hF) :
    ((referenceInitialPartition s x hx0 hx1).length : ℝ) <
      (s.common.uMax - s.common.uMin) / s.hC + 2 := by
  rw [referenceInitialPartition_clipped_count s x hx0 hx1 hf]
  exact (referenceGrid s x hx0 hx1).clippedCount_lt

theorem referenceInitialPartition_clipped_no_root (hf : s.hC < s.hF) {v : InitialCell}
    (hv : v ∈ referenceInitialPartition s x hx0 hx1) (k : ℤ) : v.origin ≠ .root k := by
  rw [referenceInitialPartition_of_lt s x hx0 hx1 hf] at hv
  exact (referenceGrid s x hx0 hx1).clippedPartition_no_root hv k

end Reference
end SqrtDiffusion.Algorithm
