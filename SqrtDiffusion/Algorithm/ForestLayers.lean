import SqrtDiffusion.Algorithm.ForestChoices

/-! # Exact layer counts in the actual all-true forest -/

noncomputable section
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.ShiftedGrid

def potentialRootDepth (g : ShiftedGrid) {f : ℝ} {m : ℕ} : g.PotentialAddress f m → Option ℕ
  | .inl _ => none
  | .inr z => some z.2.1.val

theorem potential_layer_filter_card (g : ShiftedGrid) (f : ℝ) (m n : ℕ)
    (hn : n ≤ g.fineDepth f) :
    (Finset.univ.filter (fun z : g.PotentialAddress f m => g.potentialRootDepth z = some n)).card =
      g.rootCount m * 2 ^ n := by
  classical
  rw [Finset.card_filter, Fintype.sum_sum_type]
  simp only [potentialRootDepth, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, zero_add,
    Fintype.sum_prod_type, Fintype.sum_sigma, Option.some.injEq]
  have hsum : (∑ d : Fin (g.fineDepth f + 1), ∑ _j : Fin (2 ^ d.val),
      if d.val = n then (1 : ℕ) else 0) = 2 ^ n := by
    rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (g.fineDepth f + 1))]
    · simp
    · intro d _ hd
      have hne : d.val ≠ n := by intro he; exact hd (Fin.ext he)
      simp [hne]
    · simp
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem forestNodes_all_true_layer_count (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (hn : n ≤ g.fineDepth f) :
    ((g.forestNodes hf (m := m) (fun _ => true)).filter
      (fun z => decide (g.potentialRootDepth z = some n))).length = g.rootCount m * 2 ^ n := by
  classical
  have he : (g.forestNodes hf (m := m) (fun _ => true)).toFinset = Finset.univ := by
    ext z
    simp only [List.mem_toFinset, g.forestNodes_all_true_complete hf hm, Finset.mem_univ]
  rw [← List.toFinset_card_of_nodup ((g.forestNodes_nodup hf hm (fun _ => true)).filter _),
    List.toFinset_filter, he]
  simpa only [decide_eq_true_eq] using g.potential_layer_filter_card f m n hn

end SqrtDiffusion.Algorithm.ShiftedGrid
