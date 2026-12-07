import SqrtDiffusion.Algorithm.ForestChildren

/-! # Exact frontier alternatives and last-split children -/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

theorem forestNode_leaf_or_split (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) {z : g.PotentialAddress f m}
    (hz : z ∈ g.forestNodes hf bits) : z ∈ g.forestLeaves hf bits ∨ z ∈ g.forestSplits hf bits := by
  obtain ⟨s, hs, hz⟩ := List.mem_flatMap.1 hz
  cases s with
  | inl j => exact Or.inl (List.mem_flatMap.2 ⟨.inl j, hs, hz⟩)
  | inr q =>
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hz
    rcases (DyadicTree.mem_nodes_iff _ _ _ _).1 p.property with hl | hr
    · apply Or.inl
      exact List.mem_flatMap.2 ⟨.inr q, hs,
        List.mem_map.2 ⟨⟨p.val, hl⟩, List.mem_attach _ _, rfl⟩⟩
    · apply Or.inr
      exact List.mem_flatMap.2 ⟨.inr q, hs,
        List.mem_map.2 ⟨⟨p.val, hr⟩, List.mem_attach _ _, rfl⟩⟩

theorem fine_generated_is_leaf (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) {z : g.PotentialAddress f m}
    (hz : z ∈ g.forestNodes hf bits) (hfin : (g.intervalView z).length ≤ f) :
    z ∈ g.forestLeaves hf bits :=
  (g.forestNode_leaf_or_split hf bits hz).resolve_right (g.fine_not_split hf bits hfin)

theorem final_split_children_leaves (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (bits : g.RejectionChoice f m) {z : g.PotentialAddress f m}
    (hz : z ∈ g.forestSplits hf bits)
    (hlast : ∀ a : g.CoarseAddress f m, g.coarseInclusion a = z → a.2.1.val + 1 = g.fineDepth f) :
    ∃ a : g.CoarseAddress f m, g.coarseInclusion a = z ∧
      g.coarseLeft a ∈ g.forestLeaves hf bits ∧ g.coarseRight a ∈ g.forestLeaves hf bits ∧
      f / 2 < (g.intervalView (g.coarseLeft a)).length ∧
      (g.intervalView (g.coarseLeft a)).length ≤ f ∧
      f / 2 < (g.intervalView (g.coarseRight a)).length ∧
      (g.intervalView (g.coarseRight a)).length ≤ f := by
  obtain ⟨a, ha, _, hl, hr⟩ := g.forestSplit_children hf bits hz
  have hb := g.finalChildren_lengths hf a (hlast a ha)
  exact ⟨a, ha, g.fine_generated_is_leaf hf bits hl hb.2.1,
    g.fine_generated_is_leaf hf bits hr hb.2.2.2, hb⟩

theorem forestLeaves_all_true_iff_fine (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (hm : 1 ≤ m) (z : g.PotentialAddress f m) :
    z ∈ g.forestLeaves hf (fun _ => true) ↔ (g.intervalView z).length ≤ f := by
  constructor
  · intro hz
    rcases g.forestLeaf_property hf hm (fun _ => true) hz with h | ⟨a, _, ha⟩
    · exact h
    · contradiction
  · exact g.fine_generated_is_leaf hf _ (g.forestNodes_all_true_complete hf hm z)

theorem forestLeaves_closed_cover (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) (t : ℝ) :
    (∃ z ∈ g.forestLeaves hf bits, t ∈ (g.intervalView z).closed) ↔ t ∈ Set.Icc g.origin g.terminal := by
  have h := (g.forestLeaves_chain hf hm bits).closed_cover
    ((g.forestLeaves_chain hf hm bits).nonempty_of_lt g.origin_lt_terminal) t
  simpa only [List.mem_map, exists_exists_and_eq_and] using h

theorem forestLeaves_halfOpen_unique (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) {t : ℝ} (ht : t ∈ Set.Ico g.origin g.terminal) :
    ∃! z, z ∈ g.forestLeaves hf bits ∧ t ∈ (g.intervalView z).halfOpen := by
  have hc := g.forestLeaves_chain hf hm bits
  obtain ⟨v, hv, htv⟩ := (hc.halfOpen_cover t).2 ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
  refine ⟨z, ⟨hz, htv⟩, ?_⟩
  intro w hw
  apply g.potential_endpoints_injective hf hm
  exact congrArg (fun v : InitialCell => (v.left, v.right))
    (hc.halfOpen_unique (List.mem_map_of_mem hw.1) (List.mem_map_of_mem hz) hw.2 htv)

theorem forestLeaves_interiors_disjoint (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) {z w : g.PotentialAddress f m}
    (hz : z ∈ g.forestLeaves hf bits) (hw : w ∈ g.forestLeaves hf bits) (hne : z ≠ w) :
    Disjoint (g.intervalView z).interior (g.intervalView w).interior := by
  apply (g.forestLeaves_chain hf hm bits).interiors_disjoint (List.mem_map_of_mem hz) (List.mem_map_of_mem hw)
  intro he
  exact hne (g.potential_endpoints_injective hf hm (congrArg (fun v : InitialCell => (v.left, v.right)) he))

/-- At the last coarse level a split creates precisely the two immediate fine leaves. -/
theorem final_coarse_split_children (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (hm : 1 ≤ m) (bits : g.RejectionChoice f m) (a : g.CoarseAddress f m)
    (ha : a.2.1.val + 1 = g.fineDepth f)
    (hs : g.coarseInclusion a ∈ g.forestSplits hf bits) :
    g.coarseLeft a ∈ g.forestLeaves hf bits ∧ g.coarseRight a ∈ g.forestLeaves hf bits ∧
      g.coarseLeft a ∉ g.forestSplits hf bits ∧ g.coarseRight a ∉ g.forestSplits hf bits := by
  obtain ⟨b, hb, _, hl, hr⟩ := g.forestSplit_children hf bits hs
  have he : b = a := (g.coarseAddressEquiv hf hm).injective (Subtype.ext hb)
  subst b
  have hfine := g.finalChildren_lengths hf a ha
  exact ⟨g.fine_generated_is_leaf hf bits hl hfine.2.1,
    g.fine_generated_is_leaf hf bits hr hfine.2.2.2,
    g.fine_not_split hf bits hfine.2.1, g.fine_not_split hf bits hfine.2.2.2⟩


end SqrtDiffusion.Algorithm.ShiftedGrid
