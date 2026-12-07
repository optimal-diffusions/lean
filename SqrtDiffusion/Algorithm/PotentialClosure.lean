import SqrtDiffusion.Algorithm.PotentialClassification

/-! # Equality with the literal closure under bisection of coarse parents -/

noncomputable section
namespace SqrtDiffusion.Algorithm

def InitialCell.bisectLeft (s : InitialCell) : InitialCell :=
  ⟨s.left, (s.left + s.right) / 2, s.origin⟩
def InitialCell.bisectRight (s : InitialCell) : InitialCell :=
  ⟨(s.left + s.right) / 2, s.right, s.origin⟩

namespace ShiftedGrid

inductive PotentialByBisection (g : ShiftedGrid) (f : ℝ) (m : ℕ) : InitialCell → Prop where
  | initial {s} (hs : s ∈ g.rootPartition f m) : PotentialByBisection g f m s
  | left {s} (hs : PotentialByBisection g f m s) (coarse : f < s.length) :
      PotentialByBisection g f m s.bisectLeft
  | right {s} (hs : PotentialByBisection g f m s) (coarse : f < s.length) :
      PotentialByBisection g f m s.bisectRight

theorem descendantView_bisectLeft (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    (g.descendantView k n j).bisectLeft = g.descendantView k (n + 1) (2 * j) := by
  simp only [InitialCell.bisectLeft, descendantView, g.descendantStart_left_child, g.mesh_succ]
  congr 1; ring

theorem descendantView_bisectRight (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    (g.descendantView k n j).bisectRight = g.descendantView k (n + 1) (2 * j + 1) := by
  simp only [InitialCell.bisectRight, descendantView, g.descendantStart_right_child, g.mesh_succ]
  congr 1 <;> ring

theorem rootIndex_exists (g : ShiftedGrid) {m : ℕ} {k : ℤ} (hk : g.isRoot m k) :
    ∃ q : Fin (g.rootCount m), g.rootIndex q = k := by
  obtain ⟨hl, hu⟩ := (g.isRoot_iff_indices m k).1 hk
  have h := le_trans hl hu
  have he := g.rootCount_index_end h
  let j := (k - g.firstRootIndex).toNat
  have hj : (j : ℤ) = k - g.firstRootIndex := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨j, by omega⟩, ?_⟩
  dsimp [rootIndex]
  omega

theorem initial_member_boundary_or_root (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    {s : InitialCell} (hs : s ∈ g.rootPartition f m) :
    s ∈ g.boundaryCells f m ∨ ∃ q : Fin (g.rootCount m), s = g.rootCell (g.rootIndex q) := by
  by_cases h : g.firstRootIndex ≤ g.lastRootIndex m
  · rcases (g.rootPartition_mem_iff_of_roots hf h s).1 hs with hb | hr | hb
    · obtain ⟨j, _, rfl⟩ := hb
      exact Or.inl ((g.boundaryCells_mem_iff f m _).2 ⟨hs, by intro k; simp⟩)
    · obtain ⟨k, hk, rfl⟩ := hr
      obtain ⟨q, rfl⟩ := g.rootIndex_exists hk
      exact Or.inr ⟨q, rfl⟩
    · obtain ⟨j, _, rfl⟩ := hb
      exact Or.inl ((g.boundaryCells_mem_iff f m _).2 ⟨hs, by intro k; simp⟩)
  · obtain ⟨j, _, rfl⟩ := (g.rootPartition_mem_iff_of_no_roots hf (lt_of_not_ge h) s).1 hs
    exact Or.inl ((g.boundaryCells_mem_iff f m _).2 ⟨hs, by intro k; simp⟩)

theorem initial_member_has_address (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    {s : InitialCell} (hs : s ∈ g.rootPartition f m) :
    ∃ z : g.PotentialAddress f m, g.intervalView z = s := by
  rcases g.initial_member_boundary_or_root hf hs with hb | ⟨q, rfl⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hb
    exact ⟨.inl j, hj⟩
  · refine ⟨.inr ⟨q, ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩⟩, ?_⟩
    exact g.descendantView_zero _

theorem potentialByBisection_has_address (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (hm : 1 ≤ m) {s : InitialCell} (hs : g.PotentialByBisection f m s) :
    ∃ z : g.PotentialAddress f m, g.intervalView z = s := by
  induction hs with
  | initial hs => exact g.initial_member_has_address hf hs
  | left hs hc ih =>
    obtain ⟨z, rfl⟩ := ih
    cases z with
    | inl j => exact False.elim (not_lt_of_ge (g.boundaryCells_fine hf hm (List.get_mem _ j)).2 hc)
    | inr z =>
      rcases z with ⟨q, n, j⟩
      have hn := (g.rootAddress_coarse_iff hf ⟨q, ⟨n, j⟩⟩).1 hc
      change n.val < g.fineDepth f at hn
      have hj : 2 * j.val < 2 ^ (n.val + 1) := by
        rw [pow_succ]
        have := j.isLt
        omega
      exact ⟨.inr ⟨q, ⟨⟨n.val + 1, by omega⟩, ⟨2 * j.val, hj⟩⟩⟩,
        (g.descendantView_bisectLeft _ _ _).symm⟩
  | right hs hc ih =>
    obtain ⟨z, rfl⟩ := ih
    cases z with
    | inl j => exact False.elim (not_lt_of_ge (g.boundaryCells_fine hf hm (List.get_mem _ j)).2 hc)
    | inr z =>
      rcases z with ⟨q, n, j⟩
      have hn := (g.rootAddress_coarse_iff hf ⟨q, ⟨n, j⟩⟩).1 hc
      change n.val < g.fineDepth f at hn
      have hj : 2 * j.val + 1 < 2 ^ (n.val + 1) := by
        rw [pow_succ]
        have := j.isLt
        omega
      exact ⟨.inr ⟨q, ⟨⟨n.val + 1, by omega⟩, ⟨2 * j.val + 1, hj⟩⟩⟩,
        (g.descendantView_bisectRight _ _ _).symm⟩

theorem descendantView_potentialByBisection (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} {k : ℤ} (hk : g.isRoot m k) (n j : ℕ)
    (hn : n ≤ g.fineDepth f) (hj : j < 2 ^ n) :
    g.PotentialByBisection f m (g.descendantView k n j) := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    rw [g.descendantView_zero]
    exact .initial ((g.rootPartition_root_iff hf m k).2 hk)
  | succ n ih =>
    have hp : j / 2 < 2 ^ n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa only [pow_succ] using hj
    have hpar := ih (j / 2) (by omega) hp
    have hc : f < (g.descendantView k n (j / 2)).length := by
      rw [g.descendantView_length]
      exact (g.lt_fineDepth_iff hf n).1 (by omega)
    by_cases hmod : j % 2 = 0
    · have he : 2 * (j / 2) = j := by omega
      simpa only [g.descendantView_bisectLeft, he] using PotentialByBisection.left hpar hc
    · have he : 2 * (j / 2) + 1 = j := by omega
      simpa only [g.descendantView_bisectRight, he] using PotentialByBisection.right hpar hc

theorem intervalView_potentialByBisection (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (z : g.PotentialAddress f m) : g.PotentialByBisection f m (g.intervalView z) := by
  cases z with
  | inl j => exact .initial (g.potentialSeed_mem hf (.inl j))
  | inr z =>
    exact g.descendantView_potentialByBisection hf (g.rootIndex_isRoot z.1)
      z.2.1.val z.2.2.val (by have := z.2.1.isLt; omega) z.2.2.isLt

/-- Both directions identify the literal source closure, including final fine children. -/
theorem potentialByBisection_iff_address (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (hm : 1 ≤ m) (s : InitialCell) : g.PotentialByBisection f m s ↔
      ∃ z : g.PotentialAddress f m, g.intervalView z = s := by
  constructor
  · exact g.potentialByBisection_has_address hf hm
  · rintro ⟨z, rfl⟩
    exact g.intervalView_potentialByBisection hf z

end ShiftedGrid
end SqrtDiffusion.Algorithm
