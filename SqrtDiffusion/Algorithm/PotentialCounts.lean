import SqrtDiffusion.Algorithm.PotentialIntervals

/-! # Exact finite potential counts and concrete scale bounds -/

noncomputable section
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.ShiftedGrid

theorem sum_fin_two_pow (n : ℕ) : (∑ i : Fin n, (2 : ℕ) ^ i.val) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    omega

theorem rootAddress_card (g : ShiftedGrid) (f : ℝ) (m : ℕ) :
    Fintype.card (g.RootAddress f m) = g.rootCount m * (2 ^ (g.fineDepth f + 1) - 1) := by
  simp [RootAddress, Fintype.card_prod, Fintype.card_sigma, sum_fin_two_pow]

theorem coarseAddress_card (g : ShiftedGrid) (f : ℝ) (m : ℕ) :
    Fintype.card (g.CoarseAddress f m) = g.rootCount m * (2 ^ g.fineDepth f - 1) := by
  simp [CoarseAddress, Fintype.card_prod, Fintype.card_sigma, sum_fin_two_pow]

theorem potentialAddress_card (g : ShiftedGrid) (f : ℝ) (m : ℕ) :
    Fintype.card (g.PotentialAddress f m) =
      g.boundaryCount f m + g.rootCount m * (2 ^ (g.fineDepth f + 1) - 1) := by
  change Fintype.card (Fin (g.boundaryCount f m) ⊕ g.RootAddress f m) = _
  rw [Fintype.card_sum, Fintype.card_fin, g.rootAddress_card]

theorem root_layer_card (g : ShiftedGrid) (m n : ℕ) :
    Fintype.card (Fin (g.rootCount m) × Fin (2 ^ n)) = g.rootCount m * 2 ^ n := by
  simp

theorem root_layer_count_le (g : ShiftedGrid) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (g.rootCount m : ℝ) * 2 ^ n ≤ (g.terminal - g.origin) / g.mesh n := by
  apply (le_div_iff₀ (g.mesh_pos n)).2
  have h := (le_div_iff₀ g.coarse_pos).1 (g.rootCount_le_window hm)
  calc
    (g.rootCount m : ℝ) * 2 ^ n * g.mesh n = g.rootCount m * g.coarse := by
      rw [mul_assoc, g.pow_mul_mesh]
    _ ≤ g.terminal - g.origin := h

theorem finest_layer_count_lt (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    (hfc : f ≤ g.coarse) {m : ℕ} (hm : 1 ≤ m) :
    (g.boundaryCount f m : ℝ) + g.rootCount m * (2 : ℝ) ^ g.fineDepth f <
      g.boundaryCount f m + 2 * (g.terminal - g.origin) / f := by
  have hd := sub_pos.2 g.origin_lt_terminal
  by_cases hR : g.rootCount m = 0
  · simp only [hR, Nat.cast_zero, zero_mul, add_zero]
    have := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hd) hf
    linarith
  · have hr : (0 : ℝ) < g.rootCount m := by exact_mod_cast Nat.pos_of_ne_zero hR
    have hp := mul_lt_mul_of_pos_left (g.fineDepth_pow_bounds hf hfc).2 hr
    have hc := (le_div_iff₀ g.coarse_pos).1 (g.rootCount_le_window hm)
    have hupper : (g.rootCount m : ℝ) * (2 * g.coarse / f) ≤
        2 * (g.terminal - g.origin) / f := by
      apply (le_div_iff₀ hf).2
      have he : (g.rootCount m : ℝ) * (2 * g.coarse / f) * f =
          2 * (g.rootCount m * g.coarse) := by field_simp
      rw [he]
      linarith
    linarith

theorem potential_count_lt_boundary (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    (hfc : f ≤ g.coarse) {m : ℕ} (hm : 1 ≤ m) :
    (Fintype.card (g.PotentialAddress f m) : ℝ) <
      g.boundaryCount f m + 4 * (g.terminal - g.origin) / f := by
  have hl := g.finest_layer_count_lt hf hfc hm
  rw [g.potentialAddress_card, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)), Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  have hR : (0 : ℝ) ≤ g.rootCount m := Nat.cast_nonneg _
  rw [mul_div_assoc] at hl ⊢
  nlinarith

theorem potential_count_lt (g : ShiftedGrid) {f : ℝ} (hf : 0 < f)
    (hfc : f ≤ g.coarse) {m : ℕ} (hm : 1 ≤ m) :
    (Fintype.card (g.PotentialAddress f m) : ℝ) <
      (4 * (g.terminal - g.origin) + ((m : ℝ) + 1) * g.coarse) / f + 2 := by
  have hp := g.potential_count_lt_boundary hf hfc hm
  have hb := g.boundaryCount_lt hf hm
  rw [add_div]
  linarith

end SqrtDiffusion.Algorithm.ShiftedGrid
