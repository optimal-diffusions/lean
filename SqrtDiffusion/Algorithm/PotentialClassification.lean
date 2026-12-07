import SqrtDiffusion.Algorithm.PotentialGeometry

/-! # Exact coarse/fine classification of the finite carrier -/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

theorem rootAddress_coarse_iff (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (z : g.RootAddress f m) : f < (g.rootAddressView z).length ↔ z.2.1.val < g.fineDepth f := by
  rw [rootAddressView, g.descendantView_length, ← g.lt_fineDepth_iff hf]

theorem rootAddress_fine_iff (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ}
    (z : g.RootAddress f m) : (g.rootAddressView z).length ≤ f ↔ z.2.1.val = g.fineDepth f := by
  rw [rootAddressView, g.descendantView_length, ← g.fineDepth_le_iff hf]
  have := z.2.1.isLt
  omega

def coarseInclusion (g : ShiftedGrid) {f : ℝ} {m : ℕ} (z : g.CoarseAddress f m) :
    g.PotentialAddress f m := .inr ⟨z.1, ⟨z.2.1.castSucc, z.2.2⟩⟩

def coarseAddressEquiv (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    g.CoarseAddress f m ≃ {z : g.PotentialAddress f m // f < (g.intervalView z).length} where
  toFun z := ⟨g.coarseInclusion z, (g.rootAddress_coarse_iff hf _).2 z.2.1.isLt⟩
  invFun z := by
    rcases z with ⟨z, hz⟩
    cases z with
    | inl j =>
      exact False.elim (not_lt_of_ge (g.boundaryCells_fine hf hm (List.get_mem _ j)).2 hz)
    | inr z =>
      exact ⟨z.1, ⟨⟨z.2.1.val, (g.rootAddress_coarse_iff hf z).1 hz⟩, z.2.2⟩⟩
  left_inv z := by rcases z with ⟨q, n, j⟩; rfl
  right_inv z := by
    rcases z with ⟨z, hz⟩
    apply Subtype.ext
    cases z with
    | inl j => exact False.elim (not_lt_of_ge (g.boundaryCells_fine hf hm (List.get_mem _ j)).2 hz)
    | inr z => rfl

theorem coarse_potential_card (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {z : g.PotentialAddress f m // f < (g.intervalView z).length} =
      g.rootCount m * (2 ^ g.fineDepth f - 1) := by
  rw [← Fintype.card_congr (g.coarseAddressEquiv hf hm), g.coarseAddress_card]

theorem fine_potential_card (g : ShiftedGrid) {f : ℝ} (hf : 0 < f) {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {z : g.PotentialAddress f m // (g.intervalView z).length ≤ f} =
      g.boundaryCount f m + g.rootCount m * 2 ^ g.fineDepth f := by
  classical
  have he := Fintype.card_subtype_compl (fun z : g.PotentialAddress f m => f < (g.intervalView z).length)
  simp only [not_lt] at he
  rw [g.potentialAddress_card, g.coarse_potential_card hf hm] at he
  rw [he]
  have hp : 0 < (2 : ℕ) ^ g.fineDepth f := by positivity
  rw [pow_succ]
  have hpw : 2 ^ g.fineDepth f * 2 - 1 =
      2 ^ g.fineDepth f + (2 ^ g.fineDepth f - 1) := by omega
  rw [hpw, Nat.mul_add]
  omega

end SqrtDiffusion.Algorithm.ShiftedGrid
