import SqrtDiffusion.Algorithm.FineStrip

/-! # Endpoint and coverage projections for finite interval chains

These are projections of the proved chain invariant and consumers for the
explicit fine-strip construction. Positive windows have closed coverage; an
empty fine strip contributes the empty union, not a degenerate closed cell.
-/

noncomputable section
open Set
namespace SqrtDiffusion.Algorithm

namespace IntervalChain

theorem length_pos {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) (hab : a < b) : 0 < cells.length :=
  List.length_pos_iff.mpr (h.nonempty_of_lt hab)

theorem one_le_length {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) (hab : a < b) : 1 ≤ cells.length :=
  h.length_pos hab

/-- The actual first cell starts at the left endpoint of a nonempty chain. -/
theorem head_left {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) (hne : cells ≠ []) : (cells.head hne).left = a := by
  cases h with
  | nil => exact False.elim (hne rfl)
  | cons => rfl

/-- The actual final cell ends at the right endpoint of a nonempty chain. -/
theorem getLast_right {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) (hne : cells ≠ []) : (cells.getLast hne).right = b := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | @cons s tail b hp ht ih =>
    by_cases he : tail = []
    · subst tail
      simpa using ht.eq_of_nil
    · rw [List.getLast_cons he]
      exact ih he

/-- Every valid pair of consecutive indices has matching endpoints. -/
theorem getElem_adjacent {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) (i : ℕ) (hi : i + 1 < cells.length) :
    (cells[i]'(by omega)).right = (cells[i + 1]'hi).left := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons s tail b hp ht ih =>
    cases i with
    | zero =>
      have hne : tail ≠ [] := by intro he; simp [he] at hi
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ, List.head_eq_getElem]
        using (ht.head_left hne).symm
    | succ i =>
      simpa only [List.getElem_cons_succ, Nat.succ_add] using
        ih i (by simpa using hi)

/-- Half-open cells give unique actual-cell membership throughout the window. -/
theorem existsUnique_halfOpen {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃! s : InitialCell, s ∈ cells ∧ t ∈ s.halfOpen := by
  obtain ⟨s, hs, hts⟩ := (h.halfOpen_cover t).mpr ht
  exact ⟨s, ⟨hs, hts⟩, fun v hv => h.halfOpen_unique hv.1 hs hv.2 hts⟩

end IntervalChain

/-- Positive strip windows contain at least one cell. -/
theorem fineStrip_one_le_length {u v f : ℝ} (huv : u < v) (hf : 0 < f)
    (tag : ℕ → InitialOrigin) : 1 ≤ (fineStrip u v f tag).length :=
  (fineStrip_chain huv.le hf tag).one_le_length huv

theorem fineStrip_closed_cover {u v f : ℝ} (huv : u < v) (hf : 0 < f)
    (tag : ℕ → InitialOrigin) (t : ℝ) :
    (∃ s ∈ fineStrip u v f tag, t ∈ s.closed) ↔ t ∈ Icc u v :=
  (fineStrip_chain huv.le hf tag).closed_cover
    ((fineStrip_chain huv.le hf tag).nonempty_of_lt huv) t

theorem fineStrip_closed_union {u v f : ℝ} (huv : u < v) (hf : 0 < f)
    (tag : ℕ → InitialOrigin) :
    (⋃ s ∈ fineStrip u v f tag, s.closed) = Icc u v := by
  ext t
  simpa only [Set.mem_iUnion, exists_prop] using fineStrip_closed_cover huv hf tag t

theorem fineStrip_halfOpen_cover {u v f : ℝ} (huv : u ≤ v) (hf : 0 < f)
    (tag : ℕ → InitialOrigin) (t : ℝ) :
    (∃ s ∈ fineStrip u v f tag, t ∈ s.halfOpen) ↔ t ∈ Ico u v :=
  (fineStrip_chain huv hf tag).halfOpen_cover t

theorem fineStrip_existsUnique_halfOpen {u v f t : ℝ} (huv : u ≤ v) (hf : 0 < f)
    (tag : ℕ → InitialOrigin) (ht : t ∈ Ico u v) :
    ∃! s : InitialCell, s ∈ fineStrip u v f tag ∧ t ∈ s.halfOpen :=
  (fineStrip_chain huv hf tag).existsUnique_halfOpen ht

/-- The empty strip has empty closed-cell union, for every tag function and mesh. -/
@[simp] theorem fineStrip_self_closed_union (u f : ℝ) (tag : ℕ → InitialOrigin) :
    (⋃ s ∈ fineStrip u u f tag, s.closed) = ∅ := by
  simp

@[simp] theorem fineStrip_self_halfOpen_union (u f : ℝ) (tag : ℕ → InitialOrigin) :
    (⋃ s ∈ fineStrip u u f tag, s.halfOpen) = ∅ := by
  simp

/-- The explicit fine-strip endpoint and provenance formula at every valid index. -/
theorem fineStrip_getElem {u v f : ℝ} (hf : 0 < f) (tag : ℕ → InitialOrigin)
    (j : ℕ) (hj : j < stripCount u v f) :
    (fineStrip u v f tag)[j]'(by simpa [fineStrip_length] using hj) =
      ⟨u + j * f, min v (u + (j + 1 : ℕ) * f), tag j⟩ := by
  simp [fineStrip_eq_ofFn hf]

/-- All cells, including the final truncated cell, have length in `(0,f]`. -/
theorem fineStrip_getElem_length {u v f : ℝ} (huv : u ≤ v) (hf : 0 < f)
    (tag : ℕ → InitialOrigin) (j : ℕ) (hj : j < (fineStrip u v f tag).length) :
    0 < ((fineStrip u v f tag)[j]'hj).length ∧
      ((fineStrip u v f tag)[j]'hj).length ≤ f :=
  fineStrip_member_length huv hf tag (List.getElem_mem hj)

/-- Every cell strictly before the final cell has the full fine-mesh length. -/
theorem fineStrip_getElem_length_before_last {u v f : ℝ} (hf : 0 < f)
    (tag : ℕ → InitialOrigin) (j : ℕ) (hj : j + 1 < stripCount u v f) :
    ((fineStrip u v f tag)[j]'(by rw [fineStrip_length]; omega)).length = f := by
  rw [fineStrip_getElem hf tag j (by omega)]
  exact fineStrip_full_before_last hf hj

/-- The last actual cell has exactly the remaining strip length. -/
theorem fineStrip_getLast_length {u v f : ℝ} (huv : u < v) (hf : 0 < f)
    (tag : ℕ → InitialOrigin) :
    ((fineStrip u v f tag).getLast
      ((fineStrip_chain huv.le hf tag).nonempty_of_lt huv)).length =
      (v - u) - ((stripCount u v f : ℝ) - 1) * f := by
  rw [List.getLast_eq_getElem]
  simp only [fineStrip_length]
  rw [fineStrip_getElem hf tag (stripCount u v f - 1)
    (Nat.sub_lt (stripCount_pos huv hf) (by decide))]
  exact fineStrip_last_length hf (stripCount_pos huv hf)

/-- The final remainder is positive and at most one fine mesh. -/
theorem fineStrip_last_length_bounds {u v f : ℝ} (huv : u < v) (hf : 0 < f) :
    0 < (v - u) - ((stripCount u v f : ℝ) - 1) * f ∧
      (v - u) - ((stripCount u v f : ℝ) - 1) * f ≤ f := by
  have hne := (fineStrip_chain huv.le hf InitialOrigin.wholeWindowStrip).nonempty_of_lt huv
  have h := fineStrip_member_length huv.le hf InitialOrigin.wholeWindowStrip
    (List.getLast_mem hne)
  rwa [fineStrip_getLast_length huv hf InitialOrigin.wholeWindowStrip] at h

end SqrtDiffusion.Algorithm
