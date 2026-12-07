import SqrtDiffusion.Algorithm.PotentialClosure
import Mathlib.Data.Tree.Basic

/-! # Constructed, finitely pruned binary split shapes

The rejection argument is data, not a correctness or termination certificate.
At zero remaining depth it is not read. Addresses are computed from the context.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.DyadicTree

def prune (reject : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → BinaryTree Unit
  | 0, _, _ => .nil
  | fuel + 1, n, j =>
      if reject n j then .node () (prune reject fuel (n + 1) (2 * j))
        (prune reject fuel (n + 1) (2 * j + 1)) else .nil

def leaves : BinaryTree Unit → ℕ → ℕ → List (ℕ × ℕ)
  | .nil, n, j => [(n, j)]
  | .node _ l r, n, j => leaves l (n + 1) (2 * j) ++ leaves r (n + 1) (2 * j + 1)

def nodes : BinaryTree Unit → ℕ → ℕ → List (ℕ × ℕ)
  | .nil, n, j => [(n, j)]
  | .node _ l r, n, j => (n, j) :: (nodes l (n + 1) (2 * j) ++ nodes r (n + 1) (2 * j + 1))

def splits : BinaryTree Unit → ℕ → ℕ → List (ℕ × ℕ)
  | .nil, _, _ => []
  | .node _ l r, n, j => (n, j) :: (splits l (n + 1) (2 * j) ++ splits r (n + 1) (2 * j + 1))

theorem leaves_length (t : BinaryTree Unit) (n j : ℕ) : (leaves t n j).length = t.numLeaves := by
  induction t generalizing n j <;> simp_all [leaves, BinaryTree.numLeaves]

theorem splits_length (t : BinaryTree Unit) (n j : ℕ) : (splits t n j).length = t.numNodes := by
  induction t generalizing n j <;> simp_all [splits, BinaryTree.numNodes, Nat.add_assoc, Nat.add_comm]

theorem nodes_length (t : BinaryTree Unit) (n j : ℕ) : (nodes t n j).length = 2 * t.numNodes + 1 := by
  induction t generalizing n j with
  | nil => simp [nodes, BinaryTree.numNodes]
  | node v l r ihl ihr =>
    simp only [nodes, List.length_cons, List.length_append, ihl, ihr, BinaryTree.numNodes]
    omega

theorem current_mem_nodes (t : BinaryTree Unit) (n j : ℕ) : (n, j) ∈ nodes t n j := by
  cases t <;> simp [nodes]

theorem leaves_subset_nodes (t : BinaryTree Unit) (n j : ℕ) : leaves t n j ⊆ nodes t n j := by
  induction t generalizing n j with
  | nil => exact fun _ h => h
  | node v l r ihl ihr =>
    intro a ha
    rcases List.mem_append.1 ha with hl | hr
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihl _ _ hl))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihr _ _ hr))

theorem splits_subset_nodes (t : BinaryTree Unit) (n j : ℕ) : splits t n j ⊆ nodes t n j := by
  induction t generalizing n j with
  | nil => simp [splits]
  | node v l r ihl ihr =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact current_mem_nodes _ _ _
    · rcases List.mem_append.1 ha with hl | hr
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihl _ _ hl))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihr _ _ hr))

theorem prune_height_le (reject : ℕ → ℕ → Bool) (fuel n j : ℕ) :
    (prune reject fuel n j).height ≤ fuel := by
  induction fuel generalizing n j with
  | zero => simp [prune, BinaryTree.height]
  | succ fuel ih =>
    simp only [prune]
    split_ifs
    · simp only [BinaryTree.height]
      exact Nat.succ_le_succ (max_le (ih _ _) (ih _ _))
    · simp [BinaryTree.height]

theorem prune_splits_le (reject : ℕ → ℕ → Bool) (fuel n j : ℕ) :
    (prune reject fuel n j).numNodes ≤ 2 ^ fuel - 1 := by
  induction fuel generalizing n j with
  | zero => simp [prune, BinaryTree.numNodes]
  | succ fuel ih =>
    simp only [prune]
    split_ifs
    · simp only [BinaryTree.numNodes, pow_succ]
      have hl := ih (n + 1) (2 * j)
      have hr := ih (n + 1) (2 * j + 1)
      have hp : 0 < (2 : ℕ) ^ fuel := by positivity
      omega
    · simp [BinaryTree.numNodes]

theorem nodes_depth_bounds (t : BinaryTree Unit) (n j : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ nodes t n j) : n ≤ p.1 ∧ p.1 ≤ n + t.height := by
  induction t generalizing n j with
  | nil =>
    have he : p = (n, j) := List.mem_singleton.1 hp
    subst p
    simp [BinaryTree.height]
  | node v l r ihl ihr =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨le_rfl, Nat.le_add_right _ _⟩
    · rcases List.mem_append.1 hp with hl | hr
      · have h := ihl _ _ hl
        have hh := le_max_left l.height r.height
        simp only [BinaryTree.height]
        omega
      · have h := ihr _ _ hr
        have hh := le_max_right l.height r.height
        simp only [BinaryTree.height]
        omega

theorem nodes_index_bound (t : BinaryTree Unit) (n j : ℕ) (hj : j < 2 ^ n)
    {p : ℕ × ℕ} (hp : p ∈ nodes t n j) : p.2 < 2 ^ p.1 := by
  induction t generalizing n j with
  | nil =>
    have he : p = (n, j) := List.mem_singleton.1 hp
    subst p
    exact hj
  | node v l r ihl ihr =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hj
    · rcases List.mem_append.1 hp with hl | hr
      · apply ihl _ _ (by rw [pow_succ]; omega) hl
      · apply ihr _ _ (by rw [pow_succ]; omega) hr

theorem prune_split_property (reject : ℕ → ℕ → Bool) (fuel n j : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ splits (prune reject fuel n j) n j) : p.1 < n + fuel ∧ reject p.1 p.2 = true := by
  induction fuel generalizing n j with
  | zero => simp [prune, splits] at hp
  | succ fuel ih =>
    simp only [prune] at hp
    split_ifs at hp with h
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨by omega, h⟩
      · rcases List.mem_append.1 hp with hl | hr
        · have hh := ih _ _ hl
          exact ⟨by omega, hh.2⟩
        · have hh := ih _ _ hr
          exact ⟨by omega, hh.2⟩
    · simp [splits] at hp

theorem prune_leaf_property (reject : ℕ → ℕ → Bool) (fuel n j : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ leaves (prune reject fuel n j) n j) :
    p.1 = n + fuel ∨ (p.1 < n + fuel ∧ reject p.1 p.2 = false) := by
  induction fuel generalizing n j with
  | zero =>
    have he : p = (n, j) := List.mem_singleton.1 hp
    subst p
    exact Or.inl (by omega)
  | succ fuel ih =>
    simp only [prune] at hp
    split_ifs at hp with h
    · rcases List.mem_append.1 hp with hl | hr
      · simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using ih _ _ hl
      · simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using ih _ _ hr
    · have he : p = (n, j) := List.mem_singleton.1 hp
      subst p
      exact Or.inr ⟨by omega, Bool.eq_false_iff.2 h⟩

theorem prune_all_false (fuel n j : ℕ) : prune (fun _ _ => false) fuel n j = .nil := by
  cases fuel <;> simp [prune]

def complete : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () (complete n) (complete n)

theorem prune_all_true (fuel n j : ℕ) : prune (fun _ _ => true) fuel n j = complete fuel := by
  induction fuel generalizing n j <;> simp_all [prune, complete]

theorem complete_splits (fuel : ℕ) : (complete fuel).numNodes = 2 ^ fuel - 1 := by
  induction fuel with
  | zero => simp [complete, BinaryTree.numNodes]
  | succ n ih =>
    simp only [complete, BinaryTree.numNodes, ih, pow_succ]
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    omega

theorem prune_congr_on_visited (reject other : ℕ → ℕ → Bool) (fuel n j : ℕ)
    (h : ∀ p ∈ nodes (prune reject fuel n j) n j,
      p.1 < n + fuel → reject p.1 p.2 = other p.1 p.2) :
    prune reject fuel n j = prune other fuel n j := by
  induction fuel generalizing n j with
  | zero => rfl
  | succ fuel ih =>
    have hc := h (n, j) (current_mem_nodes _ _ _) (by simp)
    simp only [prune]
    rw [← hc]
    split_ifs with hb
    · congr 1
      · apply ih
        intro p hp hd
        apply h p _ (by omega)
        simp only [prune, hb, ↓reduceIte, nodes]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hp)
      · apply ih
        intro p hp hd
        apply h p _ (by omega)
        simp only [prune, hb, ↓reduceIte, nodes]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ hp)
    · rfl

theorem leaves_nonempty (t : BinaryTree Unit) (n j : ℕ) : leaves t n j ≠ [] := by
  induction t generalizing n j with
  | nil => simp [leaves]
  | node v l r ihl _ =>
    intro h
    exact ihl _ _ (List.eq_nil_of_append_eq_nil h).1

theorem nodes_view_bounds (t : BinaryTree Unit) (g : ShiftedGrid) (k : ℤ) (n j : ℕ)
    {p : ℕ × ℕ} (hp : p ∈ nodes t n j) :
    (g.descendantView k n j).left ≤ (g.descendantView k p.1 p.2).left ∧
    (g.descendantView k p.1 p.2).right ≤ (g.descendantView k n j).right := by
  induction t generalizing n j with
  | nil =>
    have he : p = (n, j) := List.mem_singleton.1 hp
    subst p
    exact ⟨le_rfl, le_rfl⟩
  | node v l r ihl ihr =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨hl, hm, hr⟩ := g.descendantView_children_endpoints k n j
      rcases List.mem_append.1 hp with hp | hp
      · have h := ihl _ _ hp
        refine ⟨by simpa only [hl] using h.1, le_trans h.2 ?_⟩
        rw [hm, ← hr]
        exact (g.descendantView_positive _ _ _).le
      · have h := ihr _ _ hp
        refine ⟨le_trans ?_ h.1, by simpa only [hr] using h.2⟩
        rw [← hl, ← hm]
        exact (g.descendantView_positive _ _ _).le

theorem nodes_nodup (t : BinaryTree Unit) (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    (nodes t n j).Nodup := by
  induction t generalizing n j with
  | nil => simp [nodes]
  | node v l r ihl ihr =>
    apply List.nodup_cons.2
    constructor
    · intro hp
      rcases List.mem_append.1 hp with hp | hp
      · have h := (nodes_depth_bounds l (n + 1) (2 * j) hp).1
        omega
      · have h := (nodes_depth_bounds r (n + 1) (2 * j + 1) hp).1
        omega
    · apply List.nodup_append.2
      refine ⟨ihl _ _, ihr _ _, ?_⟩
      intro p hp q hpr heq
      subst q
      have hl := (nodes_view_bounds l g k (n + 1) (2 * j) hp).2
      have hr := (nodes_view_bounds r g k (n + 1) (2 * j + 1) hpr).1
      have he := (g.descendantView_children_endpoints k n j).2.1
      have hpos := g.descendantView_positive k p.1 p.2
      rw [he] at hl
      exact (not_lt_of_ge (le_trans hl hr)) hpos

theorem leaves_chain (t : BinaryTree Unit) (g : ShiftedGrid) (k : ℤ) (n j : ℕ) :
    IntervalChain (g.descendantView k n j).left
      ((leaves t n j).map (fun p => g.descendantView k p.1 p.2))
      (g.descendantView k n j).right := by
  induction t generalizing n j with
  | nil =>
    exact IntervalChain.cons _ (g.descendantView_positive _ _ _) (IntervalChain.nil _)
  | node v l r ihl ihr =>
    obtain ⟨hl, hm, hr⟩ := g.descendantView_children_endpoints k n j
    simp only [leaves, List.map_append]
    rw [← hl, ← hr]
    apply (ihl _ _).append
    rw [hm]
    exact ihr _ _


theorem split_children_mem_nodes (t : BinaryTree Unit) (n j : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ splits t n j) :
    (p.1 + 1, 2 * p.2) ∈ nodes t n j ∧ (p.1 + 1, 2 * p.2 + 1) ∈ nodes t n j := by
  induction t generalizing n j with
  | nil => simp [splits] at hp
  | node v l r ihl ihr =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (current_mem_nodes _ _ _)),
        List.mem_cons_of_mem _ (List.mem_append_right _ (current_mem_nodes _ _ _))⟩
    · rcases List.mem_append.1 hp with hp | hp
      · have h := ihl _ _ hp
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ h.1),
          List.mem_cons_of_mem _ (List.mem_append_left _ h.2)⟩
      · have h := ihr _ _ hp
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ h.1),
          List.mem_cons_of_mem _ (List.mem_append_right _ h.2)⟩

theorem leaves_sublist_nodes (t : BinaryTree Unit) (n j : ℕ) :
    (leaves t n j).Sublist (nodes t n j) := by
  induction t generalizing n j with
  | nil => exact List.Sublist.refl _
  | node v l r ihl ihr => exact ((ihl _ _).append (ihr _ _)).cons _

theorem splits_sublist_nodes (t : BinaryTree Unit) (n j : ℕ) :
    (splits t n j).Sublist (nodes t n j) := by
  induction t generalizing n j with
  | nil => exact List.nil_sublist _
  | node v l r ihl ihr => exact ((ihl _ _).append (ihr _ _)).cons_cons _


theorem mem_nodes_iff (t : BinaryTree Unit) (n j : ℕ) (p : ℕ × ℕ) :
    p ∈ nodes t n j ↔ p ∈ leaves t n j ∨ p ∈ splits t n j := by
  induction t generalizing n j with
  | nil => simp [nodes, leaves, splits]
  | node v l r ihl ihr =>
    simp only [nodes, leaves, splits, List.mem_cons, List.mem_append, ihl, ihr]
    tauto


end SqrtDiffusion.Algorithm.DyadicTree
