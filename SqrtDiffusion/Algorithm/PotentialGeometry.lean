import SqrtDiffusion.Algorithm.PotentialCounts

/-! # Geometric injectivity and bisection of the actual potential family -/

noncomputable section
open Set
namespace SqrtDiffusion.Algorithm.ShiftedGrid

def potentialSeed (g : ShiftedGrid) {f : ℝ} {m : ℕ} : g.PotentialAddress f m → InitialCell
  | .inl j => (g.boundaryCells f m).get j
  | .inr z => g.rootCell (g.rootIndex z.1)

theorem potentialSeed_mem (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (z : g.PotentialAddress f m) : g.potentialSeed z ∈ g.rootPartition f m := by
  cases z with
  | inl j => exact ((g.boundaryCells_mem_iff f m _).1 (List.get_mem _ _)).1
  | inr z => exact (g.rootPartition_root_iff hf m _).2 (g.rootIndex_isRoot z.1)

theorem intervalView_seed_bounds (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (z : g.PotentialAddress f m) :
    (g.potentialSeed z).left ≤ (g.intervalView z).left ∧
      (g.intervalView z).left < (g.intervalView z).right ∧
      (g.intervalView z).right ≤ (g.potentialSeed z).right := by
  cases z with
  | inl j =>
    have hb := (g.rootPartition_chain hf hm).member_bounds (g.potentialSeed_mem hf (.inl j))
    exact ⟨le_rfl, hb.2.1, le_rfl⟩
  | inr z =>
    have hb := g.descendant_bounds (g.rootIndex z.1) z.2.1.val z.2.2.val z.2.2.isLt
    refine ⟨hb.1, ?_, ?_⟩
    · change g.descendantStart _ _ _ < g.descendantStart _ _ _ + g.mesh _
      linarith [g.mesh_pos z.2.1.val]
    · simpa only [potentialSeed, rootCell, point_succ_index, mesh_zero, intervalView, rootAddressView, descendantView] using hb.2

theorem intervalView_bounds (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (z : g.PotentialAddress f m) :
    g.origin ≤ (g.intervalView z).left ∧ (g.intervalView z).left < (g.intervalView z).right ∧
      (g.intervalView z).right ≤ g.terminal := by
  have hs := (g.rootPartition_chain hf hm).member_bounds (g.potentialSeed_mem hf z)
  have hz := g.intervalView_seed_bounds hf hm z
  exact ⟨le_trans hs.1 hz.1, hz.2.1, le_trans hz.2.2 hs.2.2⟩

theorem potentialSeed_eq_of_left_eq (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) {z w : g.PotentialAddress f m}
    (h : (g.intervalView z).left = (g.intervalView w).left) :
    g.potentialSeed z = g.potentialSeed w := by
  have hz := g.intervalView_seed_bounds hf hm z
  have hw := g.intervalView_seed_bounds hf hm w
  apply (g.rootPartition_chain hf hm).halfOpen_unique (g.potentialSeed_mem hf z)
    (g.potentialSeed_mem hf w) (t := (g.intervalView z).left)
  · exact ⟨hz.1, lt_of_lt_of_le hz.2.1 hz.2.2⟩
  · rw [h]
    exact ⟨hw.1, lt_of_lt_of_le hw.2.1 hw.2.2⟩

/-- Endpoint-pair equality identifies the actual potential address, not merely its tag. -/
theorem potential_endpoints_injective (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) : Function.Injective
      (fun z : g.PotentialAddress f m => ((g.intervalView z).left, (g.intervalView z).right)) := by
  intro z w h
  have hl := congrArg Prod.fst h
  have hs := g.potentialSeed_eq_of_left_eq hf hm hl
  cases z with
  | inl i =>
    cases w with
    | inl j =>
      have he : i = j := (g.boundaryCells_nodup hf hm).get_inj_iff.1 hs
      exact congrArg Sum.inl he
    | inr w =>
      have hb := ((g.boundaryCells_mem_iff f m _).1 (List.get_mem (g.boundaryCells f m) i)).2
      exact False.elim (hb (g.rootIndex w.1) (congrArg InitialCell.origin hs))
  | inr z =>
    cases w with
    | inl j =>
      have hb := ((g.boundaryCells_mem_iff f m _).1 (List.get_mem (g.boundaryCells f m) j)).2
      exact False.elim (hb (g.rootIndex z.1) (congrArg InitialCell.origin hs.symm))
    | inr w =>
      rcases z with ⟨q, n, j⟩
      rcases w with ⟨r, d, i⟩
      have hr : q = r := g.rootIndex_injective m
        (InitialOrigin.root.inj (congrArg InitialCell.origin hs))
      subst r
      have hlen := congrArg (fun p : ℝ × ℝ => p.2 - p.1) h
      have hmsh : g.mesh n.val = g.mesh d.val := by
        simpa only [intervalView, rootAddressView, descendantView, add_sub_cancel_left] using hlen
      have hd : n = d := Fin.ext (g.mesh_injective hmsh)
      subst d
      have hj : j = i := by
        apply Fin.ext
        change g.descendantStart (g.rootIndex q) n.val j.val =
          g.descendantStart (g.rootIndex q) n.val i.val at hl
        unfold descendantStart at hl
        have he := mul_right_cancel₀ (ne_of_gt (g.mesh_pos n.val)) (add_left_cancel hl)
        exact_mod_cast he
      subst i
      rfl

theorem descendantStart_left_child (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    g.descendantStart k (n + 1) (2 * j) = g.descendantStart k n j := by
  simp only [descendantStart, mesh_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem descendantStart_right_child (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    g.descendantStart k (n + 1) (2 * j + 1) = g.descendantStart k n j + g.mesh (n + 1) := by
  simp only [descendantStart, mesh_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem descendantView_children_endpoints (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    (g.descendantView k (n + 1) (2 * j)).left = (g.descendantView k n j).left ∧
    (g.descendantView k (n + 1) (2 * j)).right =
      (g.descendantView k (n + 1) (2 * j + 1)).left ∧
    (g.descendantView k (n + 1) (2 * j + 1)).right = (g.descendantView k n j).right := by
  simp only [descendantView, g.descendantStart_left_child, g.descendantStart_right_child]
  refine ⟨True.intro, True.intro, ?_⟩
  rw [g.mesh_succ]
  ring

theorem descendantView_positive (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    (g.descendantView k n j).left < (g.descendantView k n j).right := by
  change _ < _ + g.mesh n
  exact lt_add_of_pos_right _ (g.mesh_pos n)

theorem descendantView_children_chain (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    IntervalChain (g.descendantView k n j).left
      [g.descendantView k (n + 1) (2 * j), g.descendantView k (n + 1) (2 * j + 1)]
      (g.descendantView k n j).right := by
  obtain ⟨hl, hm, hr⟩ := g.descendantView_children_endpoints k n j
  rw [← hl, ← hr]
  apply IntervalChain.cons _ (g.descendantView_positive _ _ _)
  rw [hm]
  exact IntervalChain.cons _ (g.descendantView_positive _ _ _) (IntervalChain.nil _)

end SqrtDiffusion.Algorithm.ShiftedGrid
