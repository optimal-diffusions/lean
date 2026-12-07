import SqrtDiffusion.Algorithm.ControllerRecords
import SqrtDiffusion.Algorithm.ControllerGeometry
import SqrtDiffusion.Algorithm.ControllerTraversal

/-! # Extracting the geometric stopping forest from actual replies

The finite choice is computed from the actual Fail log. Compatibility lemmas
below are internal induction tools; the public extraction theorem discharges
them using proved nonrepetition and the actual chronological records.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}

namespace ControllerState

def futureNodes (bits : g.RejectionChoice f m) : g.ControllerState f m X → List (g.PotentialAddress f m)
  | .ready vs _ => vs.flatMap (g.potentialTraversal bits .nodes)
  | .coarse a vs _ => (g.potentialTraversal bits .nodes (g.coarseInclusion a)).tail ++
      vs.flatMap (g.potentialTraversal bits .nodes)
  | .fine v vs _ => (g.potentialTraversal bits .nodes v).tail ++
      vs.flatMap (g.potentialTraversal bits .nodes)
  | .completed _ => []
  | .exhausted v vs _ => (v :: vs).flatMap (g.potentialTraversal bits .nodes)

def futureLeaves (bits : g.RejectionChoice f m) (s : g.ControllerState f m X) :
    List (g.PotentialAddress f m) := s.pending.flatMap (g.potentialTraversal bits .leaves)

end ControllerState

/-- Reply compatibility, subsequently proved for the extracted bits. -/
def ChoiceCompatible (bits : g.RejectionChoice f m) (s : g.ControllerState f m X) : Prop :=
  (∀ a ∈ s.memory.rejected, bits a = true) ∧
    (∀ a, g.coarseInclusion a ∈ s.memory.accepted → bits a = false)

def ControllerTraversalInvariant (hf : 0 < f) (bits : g.RejectionChoice f m)
    (s : g.ControllerState f m X) : Prop :=
  s.memory.requested ++ s.futureNodes bits = g.forestNodes hf bits ∧
    s.memory.accepted ++ s.futureLeaves bits = g.forestLeaves hf bits

variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)

theorem ControllerStep.choiceCompatible_before {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) {bits : g.RejectionChoice f m}
    (hc : ChoiceCompatible bits t) : ChoiceCompatible bits s := by
  have hp := h.reply_prefixes hf hm A N
  exact ⟨fun a ha => hc.1 a (hp.2.subset ha), fun a ha => hc.2 a (hp.1.subset ha)⟩

theorem controller_extracted_compatible (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) : ChoiceCompatible (extractedChoice s.memory) s :=
  ⟨fun _ ha => extractedChoice_rejected _ ha,
    fun _ ha => extractedChoice_accepted hf hm A N z h ha⟩

theorem ControllerStep.traversalInvariant (z : X) {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) (hr : g.ControllerReachable hf hm A N z s)
    {bits : g.RejectionChoice f m} (hs : ControllerTraversalInvariant hf bits s)
    (hc : ChoiceCompatible bits t) : ControllerTraversalInvariant hf bits t := by
  cases h with
  | finish => exact hs
  | refuse => exact hs
  | dispatchCoarse v vs d hb hco =>
    simpa only [ControllerTraversalInvariant, ControllerState.memory, ControllerState.futureNodes,
      ControllerState.futureLeaves, ControllerState.pending, ControllerMemory.reserve,
      g.testedCoarse_inclusion, List.flatMap_cons, List.append_assoc, List.singleton_append,
      ← List.cons_append, ← g.potentialNodes_eq_cons_tail] using hs
  | dispatchFine v vs d hb hfin =>
    simpa only [ControllerTraversalInvariant, ControllerState.memory, ControllerState.futureNodes,
      ControllerState.futureLeaves, ControllerState.pending, ControllerMemory.reserve,
      List.flatMap_cons, List.append_assoc, List.singleton_append,
      ← List.cons_append, ← g.potentialNodes_eq_cons_tail] using hs
  | fail a vs d =>
    have hb : bits a = true := hc.1 a (List.mem_append_right _ (List.mem_singleton_self _))
    simpa only [ControllerTraversalInvariant, ControllerState.memory, ControllerState.futureNodes,
      ControllerState.futureLeaves, ControllerState.pending, ControllerMemory.reject,
      g.potentialNodes_coarse_true bits a hb, g.potentialLeaves_coarse_true bits a hb,
      List.tail_cons, List.flatMap_cons, List.append_assoc] using hs
  | coarseSample a vs d z' =>
    have hb : bits a = false := hc.2 a (List.mem_append_right _ (List.mem_singleton_self _))
    simpa only [ControllerTraversalInvariant, ControllerState.memory, ControllerState.futureNodes,
      ControllerState.futureLeaves, ControllerState.pending, ControllerMemory.accept,
      g.potentialNodes_coarse_false bits a hb, g.potentialLeaves_coarse_false bits a hb,
      List.tail_cons, List.flatMap_cons, List.nil_append, List.append_assoc,
      List.singleton_append] using hs
  | fineSample v vs d z' =>
    have hfin := controller_fine_request hf hm A N z hr
    simpa only [ControllerTraversalInvariant, ControllerState.memory, ControllerState.futureNodes,
      ControllerState.futureLeaves, ControllerState.pending, ControllerMemory.accept,
      g.potentialTraversal_fine hf bits .nodes v hfin,
      g.potentialTraversal_fine hf bits .leaves v hfin, TreeTraversal.boundary,
      List.tail_cons, List.flatMap_cons, List.nil_append, List.append_assoc,
      List.singleton_append] using hs

theorem controller_traversal_compatible (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) (bits : g.RejectionChoice f m)
    (hc : ChoiceCompatible bits s) : ControllerTraversalInvariant hf bits s := by
  obtain ⟨n, h⟩ := h
  induction h with
  | nil =>
    simp [ControllerTraversalInvariant, controllerInitial, ControllerState.memory,
      ControllerState.futureNodes, ControllerState.futureLeaves, ControllerState.pending,
      g.potentialTraversal_initial_eq_forestTraversal]
  | snoc h hs ih =>
    exact hs.traversalInvariant hf hm A N z ⟨_, h⟩
      (ih (hs.choiceCompatible_before hf hm A N hc)) hc

/-- The bit assignment is extracted from this execution, not supplied to it. -/
theorem controller_extracted_traversal (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    ControllerTraversalInvariant hf (extractedChoice s.memory) s :=
  controller_traversal_compatible hf hm A N z h _ (controller_extracted_compatible hf hm A N z h)

theorem controller_completed_forest (z : X) {d : g.ControllerMemory f m X}
    (h : g.ControllerReachable hf hm A N z (.completed d)) :
    d.requested = g.forestNodes hf (extractedChoice d) ∧
      d.accepted = g.forestLeaves hf (extractedChoice d) := by
  simpa only [ControllerTraversalInvariant, ControllerState.memory, ControllerState.futureNodes,
    ControllerState.futureLeaves, ControllerState.pending, List.flatMap_nil, List.append_nil] using
    controller_extracted_traversal hf hm A N z h

theorem controller_exhausted_forest_prefix (z : X) {v : g.PotentialAddress f m}
    {vs : List (g.PotentialAddress f m)} {d : g.ControllerMemory f m X}
    (h : g.ControllerReachable hf hm A N z (.exhausted v vs d)) :
    d.requested.IsPrefix (g.forestNodes hf (extractedChoice d)) ∧
      d.accepted.IsPrefix (g.forestLeaves hf (extractedChoice d)) := by
  have hh := controller_extracted_traversal hf hm A N z h
  exact ⟨⟨_, hh.1⟩, ⟨_, hh.2⟩⟩

end SqrtDiffusion.Algorithm.ShiftedGrid
