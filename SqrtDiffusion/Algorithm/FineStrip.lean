import SqrtDiffusion.Algorithm.FinitePartition

/-! # Explicit fine-strip enumeration

A strip of length zero contributes no cell. A positive strip is divided from
left to right at the fine mesh, with at most the last cell shortened. The
formulas are the approved initial-partition construction, not an input partition.
-/

noncomputable section
open Set
namespace SqrtDiffusion.Algorithm

def stripCount (u v f : ℝ) : ℕ := ⌈(v - u) / f⌉₊
def stripNode (u v f : ℝ) (j : ℕ) : ℝ := min v (u + j * f)
def fineStrip (u v f : ℝ) (tag : ℕ → InitialOrigin) : List InitialCell :=
  cellsFromNodes (stripCount u v f) (stripNode u v f) tag

theorem stripCount_bounds {u v f : ℝ} (huv : u ≤ v) (hf : 0 < f) :
    (v - u) / f ≤ (stripCount u v f : ℝ) ∧
      (stripCount u v f : ℝ) < (v - u) / f + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 huv) hf.le)⟩

theorem stripCount_pos {u v f : ℝ} (huv : u < v) (hf : 0 < f) :
    0 < stripCount u v f := Nat.ceil_pos.2 (div_pos (sub_pos.2 huv) hf)

@[simp] theorem stripCount_self (u f : ℝ) : stripCount u u f = 0 := by
  simp [stripCount]

theorem strip_start_lt {u v f : ℝ} (hf : 0 < f) {j : ℕ}
    (hj : j < stripCount u v f) : u + j * f < v := by
  have h := (lt_div_iff₀ hf).1 (Nat.lt_ceil.1 hj)
  linarith

theorem stripNode_zero {u v f : ℝ} (huv : u ≤ v) : stripNode u v f 0 = u := by
  simp [stripNode, min_eq_right huv]

theorem stripNode_end {u v f : ℝ} (hf : 0 < f) :
    stripNode u v f (stripCount u v f) = v := by
  have h := (div_le_iff₀ hf).1 (Nat.le_ceil ((v - u) / f))
  exact min_eq_left (by dsimp [stripCount]; linarith)

theorem stripNode_step {u v f : ℝ} (hf : 0 < f) {j : ℕ}
    (hj : j < stripCount u v f) : stripNode u v f j < stripNode u v f (j + 1) := by
  have hleft := strip_start_lt hf hj
  rw [stripNode, min_eq_right hleft.le, stripNode]
  apply lt_min hleft
  simp only [Nat.cast_add, Nat.cast_one]
  nlinarith

theorem fineStrip_chain {u v f : ℝ} (huv : u ≤ v) (hf : 0 < f)
    (tag : ℕ → InitialOrigin) : IntervalChain u (fineStrip u v f tag) v := by
  have h := cellsFromNodes_chain (stripCount u v f) (stripNode u v f) tag
    (fun _ hj => stripNode_step hf hj)
  rw [stripNode_zero huv, stripNode_end hf] at h
  exact h

theorem fineStrip_length (u v f : ℝ) (tag : ℕ → InitialOrigin) :
    (fineStrip u v f tag).length = stripCount u v f :=
  cellsFromNodes_length _ _ _

@[simp] theorem fineStrip_self (u f : ℝ) (tag : ℕ → InitialOrigin) :
    fineStrip u u f tag = [] := by
  simp [fineStrip, cellsFromNodes]

/-- The actual left endpoints are untruncated, exactly as in the manuscript recipe. -/
theorem fineStrip_eq_ofFn {u v f : ℝ} (hf : 0 < f) (tag : ℕ → InitialOrigin) :
    fineStrip u v f tag = List.ofFn (fun j : Fin (stripCount u v f) =>
      (⟨u + j.val * f, min v (u + (j.val + 1 : ℕ) * f), tag j.val⟩ : InitialCell)) := by
  unfold fineStrip cellsFromNodes
  congr 1
  funext j
  simp only [stripNode, min_eq_right (strip_start_lt hf j.isLt).le]

theorem fineStrip_mem_iff {u v f : ℝ} (hf : 0 < f) (tag : ℕ → InitialOrigin)
    (s : InitialCell) : s ∈ fineStrip u v f tag ↔
    ∃ j < stripCount u v f,
      s = ⟨u + j * f, min v (u + (j + 1 : ℕ) * f), tag j⟩ := by
  rw [fineStrip_eq_ofFn hf]
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.isLt, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

theorem fineStrip_member_length {u v f : ℝ} (_huv : u ≤ v) (hf : 0 < f)
    (tag : ℕ → InitialOrigin) {s : InitialCell} (hs : s ∈ fineStrip u v f tag) :
    0 < s.length ∧ s.length ≤ f := by
  obtain ⟨j, hj, rfl⟩ := (fineStrip_mem_iff hf tag s).1 hs
  have hl := strip_start_lt hf hj
  have hr := min_le_right v (u + (j + 1 : ℕ) * f)
  simp only [InitialCell.length, Nat.cast_add, Nat.cast_one] at hr ⊢
  constructor
  · have := lt_min hl (show u + (j : ℝ) * f < u + ((j : ℝ) + 1) * f by nlinarith)
    linarith
  · nlinarith

theorem fineStrip_full_before_last {u v f : ℝ} (hf : 0 < f) {j : ℕ}
    (hj : j + 1 < stripCount u v f) :
    min v (u + (j + 1 : ℕ) * f) - (u + j * f) = f := by
  rw [min_eq_right (strip_start_lt hf hj).le]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

theorem fineStrip_last_length {u v f : ℝ} (hf : 0 < f)
    (hn : 0 < stripCount u v f) :
    min v (u + (stripCount u v f - 1 + 1 : ℕ) * f) -
        (u + (stripCount u v f - 1 : ℕ) * f) =
      (v - u) - ((stripCount u v f : ℝ) - 1) * f := by
  have he : stripCount u v f - 1 + 1 = stripCount u v f := by omega
  rw [he]
  have hend : min v (u + (stripCount u v f : ℝ) * f) = v := stripNode_end hf
  rw [hend, Nat.cast_sub (by omega : 1 ≤ stripCount u v f), Nat.cast_one]
  ring

end SqrtDiffusion.Algorithm
