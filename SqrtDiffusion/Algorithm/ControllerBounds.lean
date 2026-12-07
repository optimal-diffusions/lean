import SqrtDiffusion.Algorithm.AdaptiveController
import SqrtDiffusion.Algorithm.ControllerWeight

/-! # Uniform interaction bounds from the actual pending frontier

The rank counts administrative transitions only. It does not bound time spent
inside an external local procedure, and assumes no eventual-reply certificate.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.ShiftedGrid
variable {g : ShiftedGrid} {f : ℝ} {m : ℕ} {X : Type*}

namespace ControllerState

def rank : g.ControllerState f m X → ℕ
  | .ready vs _ => 2 * g.frontierWeight vs + 1
  | .coarse a vs _ => 2 * g.frontierWeight (g.coarseInclusion a :: vs)
  | .fine v vs _ => 2 * g.frontierWeight (v :: vs)
  | .completed _ | .exhausted _ _ _ => 0

/-- An awaiting request has already consumed its parent's dispatch credit. -/
def requestCredit : g.ControllerState f m X → ℕ
  | .ready vs _ => g.frontierWeight vs
  | .coarse a vs _ => g.frontierWeight (g.coarseInclusion a :: vs) - 1
  | .fine v vs _ => g.frontierWeight (v :: vs) - 1
  | .completed _ | .exhausted _ _ _ => 0

end ControllerState

variable (hf : 0 < f) (hm : 1 ≤ m) (A : ℝ) (N : ℕ)

theorem ControllerStep.rank_lt {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) : t.rank < s.rank := by
  cases h with
  | finish => simp [ControllerState.rank]
  | refuse => simp [ControllerState.rank]
  | dispatchCoarse v vs d hb hc =>
    simp only [ControllerState.rank, g.testedCoarse_inclusion]
    omega
  | dispatchFine => simp [ControllerState.rank]
  | fail a vs d =>
    simp only [ControllerState.rank, g.frontierWeight_reject_eq]
    omega
  | coarseSample a vs d z =>
    have hp := g.potentialWeight_pos (g.coarseInclusion a)
    simp only [ControllerState.rank, g.frontierWeight_cons]
    omega
  | fineSample v vs d z =>
    have hp := g.potentialWeight_pos v
    simp only [ControllerState.rank, g.frontierWeight_cons]
    omega

/-- The converse operational relation is well founded, including arbitrary raw
states. Terminal absorption, if needed later, is deliberately not a step. -/
theorem controllerStep_wellFounded :
    WellFounded (fun t s : g.ControllerState f m X => g.ControllerStep hf hm A N s t) :=
  (measure ControllerState.rank).wf.mono (fun _ _ h => h.rank_lt hf hm A N)

theorem ControllerRun.rank_add_length_le {s t : g.ControllerState f m X} {n : ℕ}
    (h : g.ControllerRun hf hm A N s n t) : t.rank + n ≤ s.rank := by
  induction h with
  | nil => omega
  | snoc h hs ih => have := hs.rank_lt hf hm A N; omega

theorem controller_transition_bound (z : X) {s : g.ControllerState f m X} {n : ℕ}
    (h : g.ControllerRun hf hm A N (g.controllerInitial hf z) n s) :
    n ≤ 2 * Fintype.card (g.PotentialAddress f m) + 1 := by
  have hh := h.rank_add_length_le hf hm A N
  simp only [controllerInitial, ControllerState.rank, g.frontierWeight_initial_eq_card hf hm] at hh
  omega

theorem ControllerStep.request_credit_le {s t : g.ControllerState f m X}
    (h : g.ControllerStep hf hm A N s t) :
    t.memory.requested.length + t.requestCredit ≤ s.memory.requested.length + s.requestCredit := by
  cases h with
  | finish => simp [ControllerState.memory, ControllerState.requestCredit]
  | refuse => simp [ControllerState.memory, ControllerState.requestCredit]
  | dispatchCoarse v vs d hb hc =>
    have hp := g.potentialWeight_pos v
    simp only [ControllerState.memory, ControllerState.requestCredit, ControllerMemory.reserve,
      List.length_append, List.length_singleton, g.testedCoarse_inclusion, g.frontierWeight_cons]
    omega
  | dispatchFine v vs d hb hc =>
    have hp := g.potentialWeight_pos v
    simp only [ControllerState.memory, ControllerState.requestCredit, ControllerMemory.reserve,
      List.length_append, List.length_singleton, g.frontierWeight_cons]
    omega
  | fail a vs d =>
    simp only [ControllerState.memory, ControllerState.requestCredit, ControllerMemory.reject,
      g.frontierWeight_reject_eq]
    omega
  | coarseSample a vs d z =>
    have hp := g.potentialWeight_pos (g.coarseInclusion a)
    simp only [ControllerState.memory, ControllerState.requestCredit, ControllerMemory.accept,
      g.frontierWeight_cons]
    omega
  | fineSample v vs d z =>
    have hp := g.potentialWeight_pos v
    simp only [ControllerState.memory, ControllerState.requestCredit, ControllerMemory.accept,
      g.frontierWeight_cons]
    omega

theorem ControllerRun.request_credit_le {s t : g.ControllerState f m X} {n : ℕ}
    (h : g.ControllerRun hf hm A N s n t) :
    t.memory.requested.length + t.requestCredit ≤ s.memory.requested.length + s.requestCredit := by
  induction h with
  | nil => exact le_rfl
  | snoc h hs ih => exact (hs.request_credit_le hf hm A N).trans ih

theorem controller_request_credit_bound (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    s.memory.requested.length + s.requestCredit ≤ Fintype.card (g.PotentialAddress f m) := by
  obtain ⟨n, h⟩ := h
  have hh := h.request_credit_le hf hm A N
  simpa only [controllerInitial, ControllerState.memory, ControllerState.requestCredit,
    List.length_nil, Nat.zero_add, g.frontierWeight_initial_eq_card hf hm] using hh

theorem controller_request_bound (z : X) {s : g.ControllerState f m X}
    (h : g.ControllerReachable hf hm A N z s) :
    s.memory.requested.length ≤ Fintype.card (g.PotentialAddress f m) := by
  have := controller_request_credit_bound hf hm A N z h
  omega

end SqrtDiffusion.Algorithm.ShiftedGrid
