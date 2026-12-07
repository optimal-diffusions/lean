import SqrtDiffusion.Algorithm.ControllerFrontier

/-! # Replied and outstanding records are derived from actual dispatches -/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}

namespace ControllerState

def outstanding : g.ControllerState f m X → List (g.PotentialAddress f m)
  | .coarse a _ _ => [g.coarseInclusion a]
  | .fine v _ _ => [v]
  | _ => []

def recorded (s : g.ControllerState f m X) : List (g.PotentialAddress f m) :=
  (s.memory.accepted ++ s.memory.rejected.map g.coarseInclusion) ++ s.outstanding

end ControllerState

variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)

theorem ControllerStep.recorded_perm {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) (hs : s.memory.requested.Perm s.recorded) :
    t.memory.requested.Perm t.recorded := by
  cases h with
  | finish => exact hs
  | refuse => exact hs
  | dispatchCoarse v vs d hb hc =>
    simp only [ControllerState.memory, ControllerState.recorded, ControllerState.outstanding,
      ControllerMemory.reserve, g.testedCoarse_inclusion, List.append_nil] at hs ⊢
    exact hs.append_right [v]
  | dispatchFine v vs d hb hc =>
    simp only [ControllerState.memory, ControllerState.recorded, ControllerState.outstanding,
      ControllerMemory.reserve, List.append_nil] at hs ⊢
    exact hs.append_right [v]
  | fail a vs d =>
    simpa only [ControllerState.memory, ControllerState.recorded, ControllerState.outstanding,
      ControllerMemory.reject, List.map_append, List.map_singleton, List.append_nil,
      List.append_assoc] using hs
  | coarseSample a vs d z =>
    simp only [ControllerState.memory, ControllerState.recorded, ControllerState.outstanding,
      ControllerMemory.accept, List.append_nil, List.append_assoc] at hs ⊢
    exact hs.trans ((List.Perm.refl d.accepted).append List.perm_append_comm)
  | fineSample v vs d z =>
    simp only [ControllerState.memory, ControllerState.recorded, ControllerState.outstanding,
      ControllerMemory.accept, List.append_nil, List.append_assoc] at hs ⊢
    exact hs.trans ((List.Perm.refl d.accepted).append List.perm_append_comm)

theorem controller_recorded_perm (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) : s.memory.requested.Perm s.recorded := by
  obtain ⟨n, h⟩ := h
  induction h with
  | nil => exact List.Perm.refl []
  | snoc h hs ih => exact hs.recorded_perm hf hm A N ih

theorem controller_recorded_nodup (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) : s.recorded.Nodup :=
  (controller_recorded_perm hf hm A N z h).nodup_iff.mp (controller_requested_nodup hf hm A N z h)

theorem controller_accept_reject_disjoint (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    List.Disjoint s.memory.accepted (s.memory.rejected.map g.coarseInclusion) := by
  have hn := (List.nodup_append.1 (controller_recorded_nodup hf hm A N z h)).1
  have hd := (List.nodup_append.1 hn).2.2
  exact List.disjoint_left.2 (fun v hv hv' => hd v hv v hv' rfl)

/-- Hindsight decisions are computed from actual coarse Fail replies. -/
def extractedChoice (d : g.ControllerMemory f m X) : g.RejectionChoice f m :=
  fun a => decide (a ∈ d.rejected)

theorem extractedChoice_rejected (d : g.ControllerMemory f m X) {a : g.CoarseAddress f m}
    (h : a ∈ d.rejected) : extractedChoice d a = true := by
  simp [extractedChoice, h]

theorem extractedChoice_accepted (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) {a : g.CoarseAddress f m}
    (ha : g.coarseInclusion a ∈ s.memory.accepted) : extractedChoice s.memory a = false := by
  have hd := controller_accept_reject_disjoint hf hm A N z h
  have hn : a ∉ s.memory.rejected := by
    intro hm
    exact List.disjoint_left.1 hd ha (List.mem_map_of_mem hm)
  simp [extractedChoice, hn]

theorem controller_rejected_requested (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) {a : g.CoarseAddress f m}
    (ha : a ∈ s.memory.rejected) : g.coarseInclusion a ∈ s.memory.requested := by
  apply (controller_recorded_perm hf hm A N z h).mem_iff.mpr
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha))

theorem extractedChoice_unrequested (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) {a : g.CoarseAddress f m}
    (ha : g.coarseInclusion a ∉ s.memory.requested) : extractedChoice s.memory a = false := by
  have hn : a ∉ s.memory.rejected := fun hh => ha (controller_rejected_requested hf hm A N z h hh)
  simp [extractedChoice, hn]

theorem extractedChoice_outstanding (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) {a : g.CoarseAddress f m}
    (ha : g.coarseInclusion a ∈ s.outstanding) : extractedChoice s.memory a = false := by
  have hd := (List.nodup_append.1 (controller_recorded_nodup hf hm A N z h)).2.2
  have hn : a ∉ s.memory.rejected := by
    intro hh
    exact hd _ (List.mem_append_right _ (List.mem_map_of_mem hh)) _ ha rfl
  simp [extractedChoice, hn]

/-- Both reply logs are chronological prefixes of every extension. -/
theorem ControllerStep.reply_prefixes {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) :
    s.memory.accepted.IsPrefix t.memory.accepted ∧ s.memory.rejected.IsPrefix t.memory.rejected := by
  cases h <;> simp only [ControllerState.memory, ControllerMemory.reserve,
    ControllerMemory.accept, ControllerMemory.reject] <;>
    constructor <;> first | exact List.prefix_rfl | exact List.prefix_append _ _

theorem ControllerRun.reply_prefixes {s t : g.ControllerState f m X} {n : ℕ}
    (h : g.ControllerRun hf hm A N s n t) :
    s.memory.accepted.IsPrefix t.memory.accepted ∧ s.memory.rejected.IsPrefix t.memory.rejected := by
  induction h with
  | nil => exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | snoc h hs ih =>
    have hh := hs.reply_prefixes hf hm A N
    exact ⟨ih.1.trans hh.1, ih.2.trans hh.2⟩

end SqrtDiffusion.Algorithm.ShiftedGrid
