import SqrtDiffusion.Algorithm.PotentialClosure

/-! # Original-shift nesting along dyadic ancestor chains -/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid

theorem pow_mul_mesh_add (g : ShiftedGrid) (n d : ℕ) :
    (2 : ℝ) ^ d * g.mesh (n + d) = g.mesh n := by
  unfold mesh
  rw [pow_add]
  field_simp

theorem descendantStart_subdescendant (g : ShiftedGrid) (k : ℤ) (n j d i : ℕ) :
    g.descendantStart k (n + d) (2 ^ d * j + i) =
      g.descendantStart k n j + (i : ℝ) * g.mesh (n + d) := by
  simp only [descendantStart, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have he := g.pow_mul_mesh_add n d
  nlinarith

theorem descendantView_ancestor_bounds (g : ShiftedGrid) (k : ℤ) (n j d i : ℕ)
    (hi : i < 2 ^ d) :
    (g.descendantView k n j).left ≤ (g.descendantView k (n + d) (2 ^ d * j + i)).left ∧
    (g.descendantView k (n + d) (2 ^ d * j + i)).right ≤ (g.descendantView k n j).right := by
  have hi' : (i : ℝ) + 1 ≤ 2 ^ d := by exact_mod_cast hi
  have hn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hm := g.mesh_pos (n + d)
  have he := g.pow_mul_mesh_add n d
  have hprod := mul_le_mul_of_nonneg_right hi' hm.le
  simp only [descendantView, g.descendantStart_subdescendant]
  constructor <;> nlinarith

theorem descendantView_nested (g : ShiftedGrid) (k : ℤ) (n j d i : ℕ)
    (hi : i < 2 ^ d) :
    (g.descendantView k (n + d) (2 ^ d * j + i)).closed ⊆ (g.descendantView k n j).closed := by
  have h := g.descendantView_ancestor_bounds k n j d i hi
  intro t ht
  exact ⟨le_trans h.1 ht.1, le_trans ht.2 h.2⟩

end SqrtDiffusion.Algorithm.ShiftedGrid
