import SqrtDiffusion.Algorithm.AdaptiveController
import SqrtDiffusion.Algorithm.ControllerSubtree

/-! # Derived reachable frontier and request nonrepetition

The invariant is proved from initialization and the actual administrative
transition constructors. It is neither an input certificate nor an assumption
that a supplied traversal is valid. Awaiting states remove only the outstanding
root from their residual cones because its dispatch is already recorded.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}

namespace ControllerState

/-- Potential addresses still available after removing an already dispatched
outstanding root. A budget refusal preserves the untouched logical frontier. -/
def remainingNodes : g.ControllerState f m X → List (g.PotentialAddress f m)
  | .ready vs _ => vs.flatMap g.potentialSubtree
  | .coarse a vs _ => (g.potentialSubtree (g.coarseInclusion a)).tail ++
      vs.flatMap g.potentialSubtree
  | .fine v vs _ => (g.potentialSubtree v).tail ++ vs.flatMap g.potentialSubtree
  | .completed _ => []
  | .exhausted v vs _ => (v :: vs).flatMap g.potentialSubtree

/-- Actual requests followed by residual potential addresses, in preorder. -/
def requestedAndRemaining (s : g.ControllerState f m X) : List (g.PotentialAddress f m) :=
  s.memory.requested ++ s.remainingNodes

end ControllerState

variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)

/-- Administrative steps can only discard addresses from the full preorder. -/
theorem ControllerStep.requestedAndRemaining_sublist {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) :
    t.requestedAndRemaining.Sublist s.requestedAndRemaining := by
  cases h with
  | finish => simp [ControllerState.requestedAndRemaining, ControllerState.remainingNodes,
      ControllerState.memory]
  | refuse => exact List.Sublist.refl _
  | dispatchCoarse v vs d hb hc =>
    simp only [ControllerState.requestedAndRemaining, ControllerState.remainingNodes,
      ControllerState.memory, ControllerMemory.reserve, g.testedCoarse_inclusion,
      List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [← List.cons_append, ← g.potentialSubtree_eq_cons_tail v]
  | dispatchFine v vs d hb hc =>
    simp only [ControllerState.requestedAndRemaining, ControllerState.remainingNodes,
      ControllerState.memory, ControllerMemory.reserve,
      List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [← List.cons_append, ← g.potentialSubtree_eq_cons_tail v]
  | fail a vs d =>
    simp only [ControllerState.requestedAndRemaining, ControllerState.remainingNodes,
      ControllerState.memory, ControllerMemory.reject, g.potentialSubtree_coarse,
      List.tail_cons, List.flatMap_cons, List.append_assoc]
    exact List.Sublist.refl _
  | coarseSample a vs d z =>
    change (d.requested ++ vs.flatMap g.potentialSubtree).Sublist
      (d.requested ++ ((g.potentialSubtree (g.coarseInclusion a)).tail ++ vs.flatMap g.potentialSubtree))
    exact (List.sublist_append_right _ _).append_left _
  | fineSample v vs d z =>
    change (d.requested ++ vs.flatMap g.potentialSubtree).Sublist
      (d.requested ++ ((g.potentialSubtree v).tail ++ vs.flatMap g.potentialSubtree))
    exact (List.sublist_append_right _ _).append_left _

theorem ControllerRun.requestedAndRemaining_sublist {s t : g.ControllerState f m X} {n : ℕ}
    (h : g.ControllerRun hf hm A N s n t) :
    t.requestedAndRemaining.Sublist s.requestedAndRemaining := by
  induction h with
  | nil => exact List.Sublist.refl _
  | snoc h hs ih => exact (hs.requestedAndRemaining_sublist hf hm A N).trans ih

/-- Every reached request/residual list lies in the exact all-true forest. -/
theorem controller_requestedAndRemaining_sublist (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    s.requestedAndRemaining.Sublist (g.forestNodes hf (fun _ => true)) := by
  obtain ⟨n, h⟩ := h
  have hs := h.requestedAndRemaining_sublist hf hm A N
  simpa only [ControllerState.requestedAndRemaining, controllerInitial, ControllerState.memory,
    ControllerState.remainingNodes, List.nil_append, g.potentialSubtree_initial_eq_forestNodes] using hs

theorem controller_requestedAndRemaining_nodup (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) : s.requestedAndRemaining.Nodup :=
  (g.forestNodes_nodup hf hm (fun _ => true)).sublist
    (controller_requestedAndRemaining_sublist hf hm A N z h)

/-- No execution requests a potential address twice. -/
theorem controller_requested_nodup (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) : s.memory.requested.Nodup := by
  exact (List.nodup_append.1 (controller_requestedAndRemaining_nodup hf hm A N z h)).1

theorem controller_remaining_nodup (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) : s.remainingNodes.Nodup := by
  exact (List.nodup_append.1 (controller_requestedAndRemaining_nodup hf hm A N z h)).2.1

theorem controller_remaining_exclude_requested (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    List.Disjoint s.memory.requested s.remainingNodes := by
  have hd := (List.nodup_append.1 (controller_requestedAndRemaining_nodup hf hm A N z h)).2.2
  exact List.disjoint_left.2 (fun v hv hv' => hd v hv v hv' rfl)

/-- At Ready states the full pending descendant cones are pairwise disjoint. -/
theorem controller_ready_cones_disjoint (z : X) (vs : List (g.PotentialAddress f m))
    (d : g.ControllerMemory f m X) (h : g.ControllerReachable hf hm A N z (.ready vs d)) :
    vs.Pairwise (fun v w => List.Disjoint (g.potentialSubtree v) (g.potentialSubtree w)) := by
  exact (List.nodup_flatMap.1 (controller_remaining_nodup hf hm A N z h)).2

/-- No previously requested address remains in any Ready-state descendant cone. -/
theorem controller_ready_cones_exclude_requested (z : X) (vs : List (g.PotentialAddress f m))
    (d : g.ControllerMemory f m X) (h : g.ControllerReachable hf hm A N z (.ready vs d)) :
    ∀ v ∈ vs, List.Disjoint d.requested (g.potentialSubtree v) := by
  intro v hv
  apply List.disjoint_left.2
  intro w hw hw'
  exact List.disjoint_left.1 (controller_remaining_exclude_requested hf hm A N z h) hw
    (List.mem_flatMap.2 ⟨v, hv, hw'⟩)

/-- The outstanding coarse address was already appended by its dispatch. -/
theorem controller_coarse_requested (z : X) (a : g.CoarseAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X)
    (h : g.ControllerReachable hf hm A N z (.coarse a vs d)) :
    g.coarseInclusion a ∈ d.requested := by
  obtain ⟨n, h⟩ := h
  cases h with
  | snoc run step =>
    cases step with
    | dispatchCoarse v vs d hb hc =>
      simp only [ControllerMemory.reserve, g.testedCoarse_inclusion]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- The outstanding fine address was already appended by its dispatch. -/
theorem controller_fine_requested (z : X) (v : g.PotentialAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X)
    (h : g.ControllerReachable hf hm A N z (.fine v vs d)) : v ∈ d.requested := by
  obtain ⟨n, h⟩ := h
  cases h with
  | snoc run step =>
    cases step with
    | dispatchFine v vs d hb hc =>
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- While awaiting a coarse reply, the requested/full-frontier intersection is
exactly the outstanding root; its strict descendants remain unrequested. -/
theorem controller_coarse_frontier_intersection (z : X) (a : g.CoarseAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X)
    (h : g.ControllerReachable hf hm A N z (.coarse a vs d))
    (w : g.PotentialAddress f m) :
    (w ∈ d.requested ∧ w ∈ (g.coarseInclusion a :: vs).flatMap g.potentialSubtree) ↔
      w = g.coarseInclusion a := by
  constructor
  · rintro ⟨hw, hf'⟩
    rw [List.flatMap_cons, g.potentialSubtree_eq_cons_tail, List.cons_append,
      List.mem_cons] at hf'
    rcases hf' with he | ht
    · exact he
    · exact False.elim (List.disjoint_left.1
        (controller_remaining_exclude_requested hf hm A N z h) hw ht)
  · rintro rfl
    exact ⟨controller_coarse_requested hf hm A N z a vs d h,
      List.mem_flatMap.2 ⟨g.coarseInclusion a, List.mem_cons_self,
        g.potentialSubtree_self_mem _⟩⟩

/-- The same sole-root exception holds while awaiting a fine reply. -/
theorem controller_fine_frontier_intersection (z : X) (v : g.PotentialAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X)
    (h : g.ControllerReachable hf hm A N z (.fine v vs d))
    (w : g.PotentialAddress f m) :
    (w ∈ d.requested ∧ w ∈ (v :: vs).flatMap g.potentialSubtree) ↔ w = v := by
  constructor
  · rintro ⟨hw, hf'⟩
    rw [List.flatMap_cons, g.potentialSubtree_eq_cons_tail, List.cons_append,
      List.mem_cons] at hf'
    rcases hf' with he | ht
    · exact he
    · exact False.elim (List.disjoint_left.1
        (controller_remaining_exclude_requested hf hm A N z h) hw ht)
  · intro he
    subst w
    exact ⟨controller_fine_requested hf hm A N z v vs d h,
      List.mem_flatMap.2 ⟨v, List.mem_cons_self, g.potentialSubtree_self_mem _⟩⟩

/-- Logical pending cones remain disjoint even during an outstanding request. -/
theorem controller_pending_cones_nodup (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    (s.pending.flatMap g.potentialSubtree).Nodup := by
  cases s with
  | ready vs d => exact controller_remaining_nodup hf hm A N z h
  | completed d => simp [ControllerState.pending]
  | exhausted v vs d => exact controller_remaining_nodup hf hm A N z h
  | coarse a vs d =>
    have hn := controller_remaining_nodup hf hm A N z h
    have hd := controller_remaining_exclude_requested hf hm A N z h
    have hr := controller_coarse_requested hf hm A N z a vs d h
    change ((g.coarseInclusion a :: vs).flatMap g.potentialSubtree).Nodup
    rw [List.flatMap_cons, g.potentialSubtree_eq_cons_tail, List.cons_append]
    exact List.nodup_cons.2 ⟨List.disjoint_left.1 hd hr, hn⟩
  | fine v vs d =>
    have hn := controller_remaining_nodup hf hm A N z h
    have hd := controller_remaining_exclude_requested hf hm A N z h
    have hr := controller_fine_requested hf hm A N z v vs d h
    change ((v :: vs).flatMap g.potentialSubtree).Nodup
    rw [List.flatMap_cons, g.potentialSubtree_eq_cons_tail, List.cons_append]
    exact List.nodup_cons.2 ⟨List.disjoint_left.1 hd hr, hn⟩

theorem controller_pending_cones_disjoint (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    s.pending.Pairwise (fun v w => List.Disjoint (g.potentialSubtree v) (g.potentialSubtree w)) :=
  (List.nodup_flatMap.1 (controller_pending_cones_nodup hf hm A N z h)).2

end SqrtDiffusion.Algorithm.ShiftedGrid
