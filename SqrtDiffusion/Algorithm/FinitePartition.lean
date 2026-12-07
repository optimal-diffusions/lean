import SqrtDiffusion.Algorithm.ShiftedGrid

/-! # Raw finite interval sequences and their proved chain invariant

Validity is a proposition proved for explicit constructions, never supplied as
an algorithm input. Empty strips are permitted, but a positive complete window
has a nonempty chain. Closed cells may share endpoints; half-open membership is
unique. No adaptive-tree or random-partition measurability claim is made here.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Algorithm

inductive InitialOrigin where
  | root (k : ℤ)
  | initialStrip (j : ℕ)
  | terminalStrip (j : ℕ)
  | wholeWindowStrip (j : ℕ)
  | clippedGrid (k : ℤ)
  deriving DecidableEq

structure InitialCell where
  left : ℝ
  right : ℝ
  origin : InitialOrigin

def InitialCell.length (s : InitialCell) : ℝ := s.right - s.left
def InitialCell.closed (s : InitialCell) : Set ℝ := Icc s.left s.right
def InitialCell.halfOpen (s : InitialCell) : Set ℝ := Ico s.left s.right
def InitialCell.interior (s : InitialCell) : Set ℝ := Ioo s.left s.right

/-- A proved positivity/adjacency invariant for the raw interval sequence. -/
inductive IntervalChain : ℝ → List InitialCell → ℝ → Prop where
  | nil (a : ℝ) : IntervalChain a [] a
  | cons (s : InitialCell) {tail : List InitialCell} {b : ℝ}
      (positive : s.left < s.right) (rest : IntervalChain s.right tail b) :
      IntervalChain s.left (s :: tail) b

namespace IntervalChain

theorem endpoints_le {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons s hp _ ih => exact le_trans hp.le ih

theorem append {a b d : ℝ} {xs ys : List InitialCell}
    (hx : IntervalChain a xs b) (hy : IntervalChain b ys d) :
    IntervalChain a (xs ++ ys) d := by
  induction hx with
  | nil => exact hy
  | cons s hp _ ih => exact .cons s hp (ih hy)

theorem nonempty_of_lt {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) (hab : a < b) : cells ≠ [] := by
  intro he
  subst cells
  cases h
  exact (lt_irrefl _ hab)

theorem member_bounds {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) {s : InitialCell} (hs : s ∈ cells) :
    a ≤ s.left ∧ s.left < s.right ∧ s.right ≤ b := by
  induction h with
  | nil => simp at hs
  | cons t hp ht ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨le_rfl, hp, ht.endpoints_le⟩
    · obtain ⟨hl, hp', hr⟩ := ih hs
      exact ⟨le_trans hp.le hl, hp', hr⟩

theorem halfOpen_cover {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) (t : ℝ) :
    (∃ s ∈ cells, t ∈ s.halfOpen) ↔ t ∈ Ico a b := by
  constructor
  · rintro ⟨s, hs, hts⟩
    obtain ⟨hl, _, hr⟩ := h.member_bounds hs
    exact ⟨le_trans hl hts.1, lt_of_lt_of_le hts.2 hr⟩
  · intro ht
    induction h with
    | nil => exact False.elim ((not_lt_of_ge ht.1) ht.2)
    | cons s hp hs ih =>
      by_cases hlt : t < s.right
      · exact ⟨s, List.mem_cons_self, ht.1, hlt⟩
      · obtain ⟨v, hv, htv⟩ := ih ⟨le_of_not_gt hlt, ht.2⟩
        exact ⟨v, List.mem_cons_of_mem _ hv, htv⟩

theorem halfOpen_unique {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) {s v : InitialCell} (hs : s ∈ cells) (hv : v ∈ cells)
    {t : ℝ} (hts : t ∈ s.halfOpen) (htv : t ∈ v.halfOpen) : s = v := by
  induction h generalizing s v with
  | nil => simp at hs
  | cons w hp hw ih =>
    rcases List.mem_cons.1 hs with he | hs
    · subst s
      rcases List.mem_cons.1 hv with he | hv
      · exact he.symm
      · have hb := (hw.member_bounds hv).1
        exact False.elim (by linarith [hts.2, htv.1])
    · rcases List.mem_cons.1 hv with he | hv
      · subst v
        have hb := (hw.member_bounds hs).1
        exact False.elim (by linarith [htv.2, hts.1])
      · exact ih hs hv hts htv

theorem interiors_disjoint {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) {s v : InitialCell} (hs : s ∈ cells) (hv : v ∈ cells)
    (hne : s ≠ v) : Disjoint s.interior v.interior := by
  rw [Set.disjoint_left]
  intro t hts htv
  exact hne (h.halfOpen_unique hs hv ⟨hts.1.le, hts.2⟩ ⟨htv.1.le, htv.2⟩)

theorem eq_of_nil {a b : ℝ} (h : IntervalChain a [] b) : a = b := by
  cases h
  rfl

theorem end_cell {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) (hne : cells ≠ []) :
    ∃ s ∈ cells, s.right = b := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | @cons s tail b hp ht ih =>
    by_cases he : tail = []
    · subst tail
      exact ⟨s, List.mem_cons_self, ht.eq_of_nil⟩
    · obtain ⟨v, hv, heq⟩ := ih he
      exact ⟨v, List.mem_cons_of_mem _ hv, heq⟩

theorem closed_cover {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) (hne : cells ≠ []) (t : ℝ) :
    (∃ s ∈ cells, t ∈ s.closed) ↔ t ∈ Icc a b := by
  constructor
  · rintro ⟨s, hs, hts⟩
    obtain ⟨hl, _, hr⟩ := h.member_bounds hs
    exact ⟨le_trans hl hts.1, le_trans hts.2 hr⟩
  · intro ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · obtain ⟨s, hs, hts⟩ := (h.halfOpen_cover t).2 ⟨ht.1, hlt⟩
      exact ⟨s, hs, hts.1, hts.2.le⟩
    · obtain ⟨s, hs, he⟩ := h.end_cell hne
      exact ⟨s, hs, by rw [← he]; exact ⟨(h.member_bounds hs).2.1.le, le_rfl⟩⟩

theorem nodup {a b : ℝ} {cells : List InitialCell}
    (h : IntervalChain a cells b) : cells.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons s hp ht ih =>
    apply List.nodup_cons.2
    refine ⟨?_, ih⟩
    intro hs
    exact (not_le_of_gt hp) (ht.member_bounds hs).1

end IntervalChain

/-- Consecutive raw cells of an explicitly specified node sequence. -/
def cellsFromNodes (n : ℕ) (node : ℕ → ℝ) (tag : ℕ → InitialOrigin) : List InitialCell :=
  List.ofFn (fun i : Fin n => ⟨node i, node (i.val + 1), tag i⟩)

theorem cellsFromNodes_length (n : ℕ) (node : ℕ → ℝ) (tag : ℕ → InitialOrigin) :
    (cellsFromNodes n node tag).length = n := by simp [cellsFromNodes]

theorem cellsFromNodes_chain (n : ℕ) (node : ℕ → ℝ) (tag : ℕ → InitialOrigin)
    (hstep : ∀ i < n, node i < node (i + 1)) :
    IntervalChain (node 0) (cellsFromNodes n node tag) (node n) := by
  induction n generalizing node tag with
  | zero => simpa [cellsFromNodes] using (IntervalChain.nil (node 0))
  | succ n ih =>
    simp only [cellsFromNodes, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.zero_add]
    apply IntervalChain.cons (⟨node 0, node 1, tag 0⟩ : InitialCell)
    · exact hstep 0 (Nat.zero_lt_succ _)
    · exact ih (fun i => node (i + 1)) (fun i => tag (i + 1))
        (fun i hi => hstep (i + 1) (by omega))

end SqrtDiffusion.Algorithm
