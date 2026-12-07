import SqrtDiffusion.Algorithm.ControllerForest
import SqrtDiffusion.Algorithm.ControllerCaps

/-! # Boundary cases of the same controller, without alternate branches -/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}
variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ)

include hm in
theorem controller_initial_pending_nonempty (z : X) :
    (g.controllerInitial (m := m) hf z).pending ≠ [] := by
  intro he
  have hc := (controller_chains (g := g) (m := m) hf hm 0 0 z ⟨0, .nil _⟩).2
  rw [he] at hc
  exact hc.nonempty_of_lt g.origin_lt_terminal rfl

/-- A zero cap refuses the first call. It does not execute a zero-cost local attempt. -/
theorem controller_zero_cap (hA : 0 < A) (z : X) :
    (g.controllerDispatch hf hm A 0 ((g.forestSeeds hf m).map g.seedAddress)
      ⟨g.origin, z, 0, [], [], []⟩).isExhausted := by
  have hn := controller_initial_pending_nonempty (g := g) (m := m) hf hm z
  cases he : ((g.forestSeeds hf m).map g.seedAddress) with
  | nil => exact False.elim (hn he)
  | cons v vs =>
    simp only [controllerDispatch, Nat.cast_zero, zero_add, ite_eq_left hA,
      ControllerState.isExhausted]

/-- If the budget cannot fund the next call after Fail, the children are already
scheduled and no reservation is refunded or advanced a second time. -/
theorem controller_refusal_after_fail (N : ℕ) (a : g.CoarseAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X)
    (hb : (N : ℝ) < d.reserved + A) :
    g.ControllerRun hf hm A N (.coarse a vs d) 2
      (.exhausted (g.coarseLeft a) (g.coarseRight a :: vs) (d.reject a)) :=
  .snoc (.snoc (.nil _) (.fail a vs d)) (.refuse _ _ _ hb)

/-- Zero returned values retain the success tag. -/
theorem completed_result_ne_budget [Zero X] (d : g.ControllerMemory f m X) :
    g.controllerResult (.completed {d with value := (0 : X)}) ≠
      some (ControllerResult.budgetExhausted : ControllerResult X) := by
  simp [controllerResult]

/-- Even the final fine level has no Fail transition. -/
theorem fine_step_only_sample (N : ℕ) (v : g.PotentialAddress f m)
    (vs : List (g.PotentialAddress f m)) (d : g.ControllerMemory f m X)
    {t : g.ControllerState f m X} (h : g.ControllerStep hf hm A N (.fine v vs d) t) :
    ∃ z, t = .ready vs (d.accept v z) := by
  cases h
  exact ⟨_, rfl⟩

include hf in
theorem final_children_are_fine (a : g.CoarseAddress f m)
    (ha : a.2.1.val + 1 = g.fineDepth f) :
    (g.intervalView (g.coarseLeft a)).length ≤ f ∧
      (g.intervalView (g.coarseRight a)).length ≤ f :=
  ⟨(g.finalChildren_lengths hf a ha).2.1, (g.finalChildren_lengths hf a ha).2.2.2⟩

include hf hm in
/-- With no roots every potential address is an unchanged initial fine strip. -/
theorem no_roots_all_fine (hroot : g.rootCount m = 0) (v : g.PotentialAddress f m) :
    (g.intervalView v).length ≤ f := by
  cases v with
  | inl j => exact (g.boundaryCells_fine hf hm (List.get_mem _ j)).2
  | inr q => have := q.1.isLt; omega

include hf hm in
/-- The generic K=0 case has no coarse address and no hidden additional level. -/
theorem depth_zero_all_fine (hK : g.fineDepth f = 0) (v : g.PotentialAddress f m) :
    (g.intervalView v).length ≤ f := by
  cases v with
  | inl j => exact (g.boundaryCells_fine hf hm (List.get_mem _ j)).2
  | inr q => exact (g.rootAddress_fine_iff hf q).2 (by have := q.2.1.isLt; omega)

theorem controller_all_samples_partition (N : ℕ) (z : X) {d : g.ControllerMemory f m X}
    (h : g.ControllerReachable hf hm A N z (.completed d)) (hno : d.rejected = []) :
    d.accepted.map g.intervalView = g.rootPartition f m := by
  have he : extractedChoice d = fun _ => false := by funext a; simp [extractedChoice, hno]
  rw [(controller_completed_forest hf hm A N z h).2, he]
  exact g.forestLeaves_all_false hf m

/-- If every actual coarse reply is Fail, the extracted completed traversal is
exactly the all-true maximal forest, including its last fine children. -/
theorem controller_all_fail_forest (N : ℕ) (z : X) {d : g.ControllerMemory f m X}
    (h : g.ControllerReachable hf hm A N z (.completed d))
    (hfail : ∀ a : g.CoarseAddress f m, g.coarseInclusion a ∉ d.accepted) :
    d.requested = g.forestNodes hf (fun _ => true) ∧
      d.accepted = g.forestLeaves hf (fun _ => true) := by
  obtain ⟨hn, hl⟩ := controller_completed_forest hf hm A N z h
  have he : ∀ a, g.coarseInclusion a ∈ g.forestNodes hf (extractedChoice d) →
      extractedChoice d a = (fun _ => true) a := by
    intro a ha
    rcases g.forestNode_leaf_or_split hf (extractedChoice d) ha with hleaf | hsplit
    · exact False.elim (hfail a (hl ▸ hleaf))
    · obtain ⟨b, hb, hbit⟩ := (g.forestSplit_property hf (extractedChoice d) hsplit).2
      have hab : b = a := (g.coarseAddressEquiv hf hm).injective (Subtype.ext hb)
      simpa only [hab] using hbit
  exact ⟨hn.trans (g.forestTraversal_congr_visited hf hm _ _ he .nodes),
    hl.trans (g.forestTraversal_congr_visited hf hm _ _ he .leaves)⟩

end SqrtDiffusion.Algorithm.ShiftedGrid
