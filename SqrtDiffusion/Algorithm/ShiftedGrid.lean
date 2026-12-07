import SqrtDiffusion.Parameters.Schedules
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.FunProp

/-! # A single shifted grid for the two distinct schedules

One shift is retained at every depth. Exact roots have a three-coarse-step
cutoff; reference full root cells end five coarse steps before the terminal
time, so their starts have a six-step cutoff. The reference reversed-scale
branch clips the same coarse grid and has no root refinement.

This module proves the grid core, not the full initial partition, finite
adaptive tree, or random-shift averaging theorem. Arbitrarily deep geometric
descendants are not claimed to be actual attempted intervals.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Algorithm

/-- The actual uniform law on the one coarse-scale shift. -/
def shiftLaw (c : ℝ) : Measure ℝ :=
  (ENNReal.ofReal c)⁻¹ • volume.restrict (Icc 0 c)

/-- This is Mathlib's conditioned Lebesgue measure, specialized to the shift interval. -/
theorem shiftLaw_eq_cond (c : ℝ) :
    shiftLaw c = ProbabilityTheory.cond volume (Icc 0 c) := by
  simp only [shiftLaw, ProbabilityTheory.cond, Real.volume_Icc, sub_zero]

theorem shiftLaw_isProbabilityMeasure {c : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (shiftLaw c) := by
  rw [shiftLaw_eq_cond]
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · simpa only [Real.volume_Icc, sub_zero] using
      (ne_of_gt (ENNReal.ofReal_pos.mpr hc))
  · simpa only [Real.volume_Icc, sub_zero] using
      (ENNReal.ofReal_ne_top : ENNReal.ofReal c ≠ ⊤)

theorem shiftLaw_ae_mem (c : ℝ) : ∀ᵐ x ∂shiftLaw c, x ∈ Icc 0 c := by
  rw [shiftLaw_eq_cond]
  exact ProbabilityTheory.ae_cond_mem measurableSet_Icc

theorem shiftLaw_Icc {c : ℝ} (hc : 0 < c) : shiftLaw c (Icc 0 c) = 1 := by
  simp only [shiftLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
    Set.inter_self, Real.volume_Icc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hc)) ENNReal.ofReal_ne_top

/-- An affine point map with an explicit common shift argument. -/
def shiftedPoint (a c x : ℝ) (n : ℕ) (k : ℤ) : ℝ := a + x + k * (c / (2 : ℝ) ^ n)

theorem continuous_shiftedPoint (a c : ℝ) (n : ℕ) (k : ℤ) :
    Continuous (fun x => shiftedPoint a c x n k) := by
  unfold shiftedPoint
  fun_prop

theorem measurable_shiftedPoint (a c : ℝ) (n : ℕ) (k : ℤ) :
    Measurable (fun x => shiftedPoint a c x n k) :=
  (continuous_shiftedPoint a c n k).measurable

structure ShiftedGrid where
  origin : ℝ
  terminal : ℝ
  coarse : ℝ
  shift : ℝ
  origin_lt_terminal : origin < terminal
  coarse_pos : 0 < coarse
  shift_nonneg : 0 ≤ shift
  shift_le_coarse : shift ≤ coarse

namespace ShiftedGrid

def mesh (g : ShiftedGrid) (n : ℕ) : ℝ := g.coarse / (2 : ℝ) ^ n
def point (g : ShiftedGrid) (n : ℕ) (k : ℤ) : ℝ := shiftedPoint g.origin g.coarse g.shift n k
def cell (g : ShiftedGrid) (n : ℕ) (k : ℤ) : Set ℝ := Icc (g.point n k) (g.point n (k + 1))
def cellInterior (g : ShiftedGrid) (n : ℕ) (k : ℤ) : Set ℝ := Ioo (g.point n k) (g.point n (k + 1))

theorem mesh_pos (g : ShiftedGrid) (n : ℕ) : 0 < g.mesh n :=
  div_pos g.coarse_pos (by positivity)

@[simp] theorem mesh_zero (g : ShiftedGrid) : g.mesh 0 = g.coarse := by simp [mesh]

theorem mesh_succ (g : ShiftedGrid) (n : ℕ) : g.mesh (n + 1) = g.mesh n / 2 := by
  simp only [mesh, pow_succ]
  ring

theorem point_eq (g : ShiftedGrid) (n : ℕ) (k : ℤ) :
    g.point n k = g.origin + g.shift + k * g.mesh n := rfl

theorem point_succ_index (g : ShiftedGrid) (n : ℕ) (k : ℤ) :
    g.point n (k + 1) = g.point n k + g.mesh n := by
  simp only [point_eq, Int.cast_add, Int.cast_one]
  ring

theorem point_lt_succ (g : ShiftedGrid) (n : ℕ) (k : ℤ) : g.point n k < g.point n (k + 1) := by
  rw [point_succ_index]
  linarith [g.mesh_pos n]

theorem point_child_left (g : ShiftedGrid) (n : ℕ) (k : ℤ) :
    g.point (n + 1) (2 * k) = g.point n k := by
  simp only [point_eq, mesh_succ, Int.cast_mul, Int.cast_ofNat]
  ring

theorem point_child_mid (g : ShiftedGrid) (n : ℕ) (k : ℤ) :
    g.point (n + 1) (2 * k + 1) = g.point n k + g.mesh n / 2 := by
  simp only [point_eq, mesh_succ, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  ring

theorem point_child_right (g : ShiftedGrid) (n : ℕ) (k : ℤ) :
    g.point (n + 1) (2 * k + 2) = g.point n (k + 1) := by
  simp only [point_eq, mesh_succ, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  ring

theorem children_cover (g : ShiftedGrid) (n : ℕ) (k : ℤ) :
    g.cell (n + 1) (2 * k) ∪ g.cell (n + 1) (2 * k + 1) = g.cell n k := by
  have he : (2 * k + 1 + 1 : ℤ) = 2 * k + 2 := by omega
  simp only [cell, he, point_child_left, point_child_mid, point_child_right]
  rw [point_succ_index]
  have hp := g.mesh_pos n
  ext t
  simp only [mem_union, mem_Icc]
  constructor
  · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  · intro h
    by_cases hm : t ≤ g.point n k + g.mesh n / 2
    · exact Or.inl ⟨h.1, hm⟩
    · exact Or.inr ⟨(lt_of_not_ge hm).le, h.2⟩

theorem point_succ_le_of_lt (g : ShiftedGrid) (n : ℕ) {k l : ℤ} (hkl : k < l) :
    g.point n (k + 1) ≤ g.point n l := by
  have hcast : (k : ℝ) + 1 ≤ l := by exact_mod_cast (by omega : k + 1 ≤ l)
  simp only [point_eq, Int.cast_add, Int.cast_one]
  linarith [mul_le_mul_of_nonneg_right hcast (g.mesh_pos n).le]

theorem cellInteriors_disjoint (g : ShiftedGrid) (n : ℕ) {k l : ℤ} (hkl : k ≠ l) :
    Disjoint (g.cellInterior n k) (g.cellInterior n l) := by
  rw [Set.disjoint_left]
  intro t ht hu
  rcases lt_or_gt_of_ne hkl with h | h
  · have hb := g.point_succ_le_of_lt n h
    exact (not_lt_of_ge hb) (lt_trans hu.1 ht.2)
  · have hb := g.point_succ_le_of_lt n h
    exact (not_lt_of_ge hb) (lt_trans ht.1 hu.2)

theorem children_interiors_disjoint (g : ShiftedGrid) (n : ℕ) (k : ℤ) :
    Disjoint (g.cellInterior (n + 1) (2 * k)) (g.cellInterior (n + 1) (2 * k + 1)) :=
  g.cellInteriors_disjoint (n + 1) (by omega)

/-- Endpoint-margin predicate; root existence is never presumed. -/
def isRoot (g : ShiftedGrid) (margin : ℝ) (k : ℤ) : Prop :=
  g.origin ≤ g.point 0 k ∧ g.point 0 k + margin * g.coarse ≤ g.terminal

def exactRoot (g : ShiftedGrid) (k : ℤ) : Prop := g.isRoot 3 k
/-- Reference roots are used only in the non-reversed-scale branch. -/
def referenceRoot (g : ShiftedGrid) (hF : ℝ) (k : ℤ) : Prop :=
  hF ≤ g.coarse ∧ g.isRoot 6 k

theorem root_iff_cell_subset (g : ShiftedGrid) (margin : ℝ) (k : ℤ) :
    g.isRoot margin k ↔ g.cell 0 k ⊆ Icc g.origin (g.terminal - (margin - 1) * g.coarse) := by
  have hc := g.coarse_pos
  simp only [isRoot, cell, point_succ_index, mesh_zero]
  constructor
  · intro h t ht
    constructor <;> nlinarith [h.1, h.2, ht.1, ht.2]
  · intro h
    have hl := h (show g.point 0 k ∈ Icc (g.point 0 k) (g.point 0 k + g.coarse) by
      constructor <;> linarith)
    have hr := h (show g.point 0 k + g.coarse ∈ Icc (g.point 0 k) (g.point 0 k + g.coarse) by
      constructor <;> linarith)
    constructor <;> nlinarith [hl.1, hr.2]

theorem exactRoot_iff (g : ShiftedGrid) (k : ℤ) :
    g.exactRoot k ↔ g.cell 0 k ⊆ Icc g.origin (g.terminal - 2 * g.coarse) := by
  convert g.root_iff_cell_subset 3 k using 1 <;> norm_num [exactRoot]

theorem referenceRoot_iff (g : ShiftedGrid) (hF : ℝ) (k : ℤ) :
    g.referenceRoot hF k ↔ hF ≤ g.coarse ∧
      g.cell 0 k ⊆ Icc g.origin (g.terminal - 5 * g.coarse) := by
  simp only [referenceRoot, g.root_iff_cell_subset]
  norm_num

/-- All root indices are bounded, including when this set is empty. -/
theorem roots_finite (g : ShiftedGrid) (margin : ℝ) : {k : ℤ | g.isRoot margin k}.Finite := by
  apply (Set.finite_Icc
    ⌈(g.origin - (g.origin + g.shift)) / g.coarse⌉
    ⌊(g.terminal - margin * g.coarse - (g.origin + g.shift)) / g.coarse⌋).subset
  intro k hk
  have h := hk
  simp only [isRoot, point_eq, mesh_zero] at h
  constructor
  · apply Int.ceil_le.2
    apply (div_le_iff₀ g.coarse_pos).2
    linarith [h.1]
  · apply Int.le_floor.2
    apply (le_div_iff₀ g.coarse_pos).2
    linarith [h.2]

theorem exactRoots_finite (g : ShiftedGrid) : {k : ℤ | g.exactRoot k}.Finite :=
  g.roots_finite 3

theorem referenceRoots_finite (g : ShiftedGrid) (hF : ℝ) :
    {k : ℤ | g.referenceRoot hF k}.Finite :=
  (g.roots_finite 6).subset (fun _ h => h.2)

/-- Short windows can have no roots, and are not excluded from the interface. -/
theorem no_root_of_short_window (g : ShiftedGrid) {margin : ℝ}
    (hshort : g.terminal - g.origin < margin * g.coarse) (k : ℤ) :
    ¬ g.isRoot margin k := by
  intro h
  linarith [h.1, h.2]

/-- Membership retains a valid original exact root and its within-root dyadic index. -/
def exactDescendant (g : ShiftedGrid) (root : ℤ) (n j : ℕ) : Prop :=
  g.exactRoot root ∧ j < 2 ^ n

/-- Reference membership also retains the non-reversed-scale branch condition. -/
def referenceDescendant (g : ShiftedGrid) (hF : ℝ) (root : ℤ) (n j : ℕ) : Prop :=
  g.referenceRoot hF root ∧ j < 2 ^ n

theorem not_exactDescendant_of_not_root (g : ShiftedGrid) {root : ℤ}
    (hr : ¬ g.exactRoot root) (n j : ℕ) : ¬ g.exactDescendant root n j :=
  fun h => hr h.1

theorem not_referenceDescendant_of_not_root (g : ShiftedGrid) {hF : ℝ} {root : ℤ}
    (hr : ¬ g.referenceRoot hF root) (n j : ℕ) : ¬ g.referenceDescendant hF root n j :=
  fun h => hr h.1

/-- Descendants remember their original root index, rather than resetting a grid. -/
def descendantStart (g : ShiftedGrid) (root : ℤ) (n j : ℕ) : ℝ :=
  g.point 0 root + j * g.mesh n

def descendantCell (g : ShiftedGrid) (root : ℤ) (n j : ℕ) : Set ℝ :=
  Icc (g.descendantStart root n j) (g.descendantStart root n j + g.mesh n)

theorem pow_mul_mesh (g : ShiftedGrid) (n : ℕ) : (2 : ℝ) ^ n * g.mesh n = g.coarse := by
  unfold mesh
  field_simp

theorem mesh_le_coarse (g : ShiftedGrid) (n : ℕ) : g.mesh n ≤ g.coarse := by
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith [g.pow_mul_mesh n, g.mesh_pos n]

theorem descendantStart_eq_point (g : ShiftedGrid) (root : ℤ) (n j : ℕ) :
    g.descendantStart root n j = g.point n ((2 : ℤ) ^ n * root + j) := by
  simp only [descendantStart, point_eq, mesh_zero, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  rw [← g.pow_mul_mesh n]
  ring

theorem descendant_bounds (g : ShiftedGrid) (root : ℤ) (n j : ℕ) (hj : j < 2 ^ n) :
    g.point 0 root ≤ g.descendantStart root n j ∧
      g.descendantStart root n j + g.mesh n ≤ g.point 0 root + g.coarse := by
  have hjcast : (j : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast (by omega : j + 1 ≤ 2 ^ n)
  have hmul := mul_le_mul_of_nonneg_right hjcast (g.mesh_pos n).le
  rw [g.pow_mul_mesh n] at hmul
  unfold descendantStart
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (g.mesh_pos n).le)
  · linarith

theorem descendant_subset_root (g : ShiftedGrid) (root : ℤ) (n j : ℕ) (hj : j < 2 ^ n) :
    g.descendantCell root n j ⊆ g.cell 0 root := by
  obtain ⟨hl, hr⟩ := g.descendant_bounds root n j hj
  intro t ht
  change _ ≤ t ∧ t ≤ _
  rw [g.point_succ_index, g.mesh_zero]
  exact ⟨le_trans hl ht.1, le_trans ht.2 hr⟩

theorem exact_descendant_lookahead (g : ShiftedGrid) {root : ℤ} (hr : g.exactRoot root)
    (n j : ℕ) (hj : j < 2 ^ n) : g.descendantStart root n j + 3 * g.mesh n ≤ g.terminal := by
  have hb := (g.descendant_bounds root n j hj).2
  have hm := g.mesh_le_coarse n
  have hx := hr.2
  linarith

theorem reference_descendant_lookahead (g : ShiftedGrid) {hF : ℝ} {root : ℤ}
    (hr : g.referenceRoot hF root) (n j : ℕ) (hj : j < 2 ^ n) :
    g.descendantStart root n j + 5 * g.mesh n ≤ g.terminal := by
  have hb := (g.descendant_bounds root n j hj).2
  have hm := g.mesh_le_coarse n
  have hx := hr.2.2
  linarith [g.coarse_pos]

/-- Membership supplies both the original root and its dyadic containment. -/
theorem exactDescendant_geometry (g : ShiftedGrid) {root : ℤ} {n j : ℕ}
    (h : g.exactDescendant root n j) :
    g.descendantCell root n j ⊆ g.cell 0 root ∧
      g.descendantStart root n j + 3 * g.mesh n ≤ g.terminal :=
  ⟨g.descendant_subset_root root n j h.2, g.exact_descendant_lookahead h.1 n j h.2⟩

theorem referenceDescendant_geometry (g : ShiftedGrid) {hF : ℝ} {root : ℤ} {n j : ℕ}
    (h : g.referenceDescendant hF root n j) :
    g.descendantCell root n j ⊆ g.cell 0 root ∧
      g.descendantStart root n j + 5 * g.mesh n ≤ g.terminal :=
  ⟨g.descendant_subset_root root n j h.2, g.reference_descendant_lookahead h.1 n j h.2⟩

/-- The retained all-fine branch clips the original depth-zero grid at both ends. -/
def clippedLeft (g : ShiftedGrid) (k : ℤ) : ℝ := max g.origin (g.point 0 k)
def clippedRight (g : ShiftedGrid) (k : ℤ) : ℝ := min g.terminal (g.point 0 (k + 1))
def allFineCell (g : ShiftedGrid) (hF : ℝ) (k : ℤ) : Prop :=
  g.coarse < hF ∧ g.clippedLeft k < g.clippedRight k

theorem allFineCell_geometry (g : ShiftedGrid) {hF : ℝ} {k : ℤ}
    (h : g.allFineCell hF k) :
    g.origin ≤ g.clippedLeft k ∧ g.clippedRight k ≤ g.terminal ∧
      0 < g.clippedRight k - g.clippedLeft k ∧
      g.clippedRight k - g.clippedLeft k ≤ g.coarse ∧
      g.clippedRight k - g.clippedLeft k < hF := by
  have hl : g.point 0 k ≤ g.clippedLeft k := le_max_right _ _
  have hr : g.clippedRight k ≤ g.point 0 (k + 1) := min_le_right _ _
  rw [g.point_succ_index, g.mesh_zero] at hr
  refine ⟨le_max_left _ _, min_le_left _ _, sub_pos.2 h.2, ?_, ?_⟩ <;> linarith [h.1]

end ShiftedGrid

variable {c : Parameters.Constants} {data : Parameters.ProblemData}

/-- The exact numerical schedule supplies the concrete window and coarse mesh. -/
def exactGrid (p : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ p.hC) :
    ShiftedGrid :=
  ⟨p.common.uMin, p.common.uMax, p.hC, x, p.common.uMin_lt_uMax, p.hC_pos, hx0, hx1⟩

/-- The reference schedule uses the same construction in both scale-order branches. -/
def referenceGrid (p : Parameters.ReferenceSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ p.hC) :
    ShiftedGrid :=
  ⟨p.common.uMin, p.common.uMax, p.hC, x, p.common.uMin_lt_uMax, p.hC_pos, hx0, hx1⟩

end SqrtDiffusion.Algorithm
