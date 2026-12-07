import SqrtDiffusion.Algorithm.DyadicTree

/-! # Initial seeds in the original partition order

The inverse below is taken only for the explicitly constructed initial list;
its existence and uniqueness are proved. It is not supplied by a caller.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

abbrev ForestSeed (g : ShiftedGrid) (f : ℝ) (m : ℕ) :=
  Fin (g.boundaryCount f m) ⊕ Fin (g.rootCount m)

def seedAddress (g : ShiftedGrid) {f : ℝ} {m : ℕ} :
    g.ForestSeed f m → g.PotentialAddress f m
  | .inl j => .inl j
  | .inr q => .inr ⟨q, ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩⟩

def seedView (g : ShiftedGrid) {f : ℝ} {m : ℕ} : g.ForestSeed f m → InitialCell
  | .inl j => (g.boundaryCells f m).get j
  | .inr q => g.rootCell (g.rootIndex q)

theorem seedAddress_view (g : ShiftedGrid) {f : ℝ} {m : ℕ} (s : g.ForestSeed f m) :
    g.intervalView (g.seedAddress s) = g.seedView s := by
  cases s with
  | inl j => rfl
  | inr q => exact g.descendantView_zero _

theorem seedAddress_injective (g : ShiftedGrid) (f : ℝ) (m : ℕ) :
    Function.Injective (@seedAddress g f m) := by
  intro s t h
  cases s <;> cases t <;> simp_all [seedAddress]

theorem seedView_injective (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (@seedView g f m) := by
  intro s t h
  apply g.seedAddress_injective f m
  apply g.potential_endpoints_injective hf hm
  simpa only [g.seedAddress_view] using congrArg (fun v : InitialCell => (v.left, v.right)) h

theorem seedView_mem (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (s : g.ForestSeed f m) : g.seedView s ∈ g.rootPartition f m := by
  cases s with
  | inl j => exact ((g.boundaryCells_mem_iff f m _).1 (List.get_mem _ j)).1
  | inr q => exact (g.rootPartition_root_iff hf m _).2 (g.rootIndex_isRoot q)

theorem initial_member_has_seed (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    {v : InitialCell} (hv : v ∈ g.rootPartition f m) :
    ∃ s : g.ForestSeed f m, g.seedView s = v := by
  rcases g.initial_member_boundary_or_root hf hv with hb | ⟨q, rfl⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hb
    exact ⟨.inl j, hj⟩
  · exact ⟨.inr q, rfl⟩

def initialSeed (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (v : {v // v ∈ g.rootPartition f m}) : g.ForestSeed f m :=
  Classical.choose (g.initial_member_has_seed hf v.property)

theorem initialSeed_view (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (v : {v // v ∈ g.rootPartition f m}) : g.seedView (g.initialSeed hf v) = v.val :=
  Classical.choose_spec (g.initial_member_has_seed hf v.property)

def forestSeeds (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) (m : ℕ) : List (g.ForestSeed f m) :=
  (g.rootPartition f m).attach.map (g.initialSeed hf)

theorem forestSeeds_view (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) (m : ℕ) :
    (g.forestSeeds hf m).map g.seedView = g.rootPartition f m := by
  simp only [forestSeeds, List.map_map, Function.comp_def, g.initialSeed_view]
  exact List.attach_map_subtype_val _

theorem forestSeeds_length (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) (m : ℕ) :
    (g.forestSeeds hf m).length = (g.rootPartition f m).length := by
  simp [forestSeeds]

theorem forestSeeds_nodup (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    (g.forestSeeds hf m).Nodup := by
  exact List.Nodup.of_map (g.seedView) (by rw [g.forestSeeds_view]; exact (g.rootPartition_chain hf hm).nodup)

theorem mem_forestSeeds (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m)
    (s : g.ForestSeed f m) : s ∈ g.forestSeeds hf m := by
  have h := g.seedView_mem hf s
  rw [← g.forestSeeds_view hf m] at h
  obtain ⟨t, ht, he⟩ := List.mem_map.1 h
  have heq := g.seedView_injective hf hm he
  simpa only [heq] using ht

theorem forestSeeds_perm_univ (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    (g.forestSeeds hf m).Perm (Finset.univ : Finset (g.ForestSeed f m)).toList := by
  classical
  apply (List.perm_ext_iff_of_nodup (g.forestSeeds_nodup hf hm) (Finset.nodup_toList _)).2
  intro s
  simp only [g.mem_forestSeeds hf hm, Finset.mem_toList, Finset.mem_univ]

end SqrtDiffusion.Algorithm.ShiftedGrid
