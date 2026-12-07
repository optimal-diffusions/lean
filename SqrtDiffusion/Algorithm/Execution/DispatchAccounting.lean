import SqrtDiffusion.Algorithm.Execution.DispatchTrace

/-! # Controller soundness and exact ledger accounting of actual raw executions -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance

namespace DispatchTrace
variable {pending d result trace}
variable (h : DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace)
include h

/-- Every administrative transition is the old source controller's actual transition. -/
theorem controllerRun : ∃ n, ExactControllerRun schedule shift hx0 hx1 N (.ready pending d) n result.state := by
  induction h with
  | completed d => exact ⟨1, .snoc (.nil _) (.finish _)⟩
  | exhausted v vs d hb => exact ⟨1, .snoc (.nil _) (.refuse _ _ _ hb)⟩
  | fine v vs d hb hf out trace hr => exact ⟨1, .snoc (.nil _) (.dispatchFine _ _ _ hb hf)⟩
  | coarseReady v vs d hb hc out trace hr hp => exact ⟨1, .snoc (.nil _) (.dispatchCoarse _ _ _ hb hc)⟩
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1 + 1, (hn.prepend schedule.hF_pos (by decide) A N (.fail _ _ _)).prepend
      schedule.hF_pos (by decide) A N (.dispatchCoarse _ _ _ hb hc)⟩

/-- A coarse handoff has its computed prepared flag, never a supplied success flag. -/
theorem prepared : result.1.prepared := by
  induction h with
  | completed | exhausted | fine => trivial
  | coarseReady v vs d hb hc out trace hr hp => exact hp
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih => exact ih

/-- The complete raw trace is charged by the actual local returned records. -/
theorem exact_cost : trace.length = (result.2.map DispatchAttempt.cost).sum := by
  induction h with
  | completed | exhausted => rfl
  | fine v vs d hb hf out trace hr =>
    simpa [DispatchAttempt.cost, dispatchFineCost] using
      (exactFinePredictor_call_count schedule shift hx0 hx1 ⟨v,hf⟩ d.value).replies_length hr
  | coarseReady v vs d hb hc out trace hr hp =>
    simpa [DispatchAttempt.cost] using
      exactCoarsePrecorrector_replies_count schedule shift hx0 hx1 Cstar _ _ _ _ _ hr
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    have hl := exactCoarsePrecorrector_replies_count schedule shift hx0 hx1 Cstar _ _ _ _ _ hr
    simp only [List.length_append, hl, ih, DispatchResult.prepend, List.map_cons,
      List.sum_cons, DispatchAttempt.cost]

theorem cost_le : trace.length ≤ result.2.length * dispatchCoarseCost schedule.common.J := by
  induction h with
  | completed | exhausted => simp
  | fine v vs d hb hf out trace hr =>
    have hf := (exactFinePredictor_call_count schedule shift hx0 hx1 ⟨v,hf⟩ d.value).replies_length hr
    have hb := dispatchFineCost_le_coarse schedule.common.J
    simpa [hf, dispatchFineCost] using hb
  | coarseReady v vs d hb hc out trace hr hp =>
    simpa [dispatchCoarseCost] using
      (exactCoarsePrecorrector_atMost schedule shift hx0 hx1 Cstar _ _ _ _ _).replies_length hr
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    have hl := (exactCoarsePrecorrector_atMost schedule shift hx0 hx1 Cstar _ _ _ _ _).replies_length hr
    simp only [List.length_append, DispatchResult.prepend, List.length_cons]
    unfold dispatchCoarseCost at *
    nlinarith

/-- No acceptance, time advance or value substitution occurs before a corrector. -/
theorem unchanged : result.state.memory.time = d.time ∧ result.state.memory.value = d.value ∧
    result.state.memory.accepted = d.accepted := by
  induction h with
  | completed | exhausted | fine | coarseReady => exact ⟨rfl, rfl, rfl⟩
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih => exact ih

/-- Every funded attempt is reserved exactly once; all failed attempts remain charged. -/
theorem reservations : result.state.memory.reserved = d.reserved + (result.2.length : ℝ) * A := by
  induction h with
  | completed | exhausted => simp [DispatchResult.state, DispatchBoundary.state, ControllerState.memory]
  | fine | coarseReady => simp [DispatchResult.state, DispatchBoundary.state, ControllerState.memory,
      ControllerMemory.reserve]
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    dsimp only [ControllerMemory.reserve, ControllerMemory.reject] at ih
    change result.state.memory.reserved = d.reserved + ((result.2.length + 1 : ℕ) : ℝ) * A
    push_cast
    linarith [ih]

theorem requested : result.state.memory.requested = d.requested ++ result.2.map DispatchAttempt.address := by
  induction h with
  | completed | exhausted => simp [DispatchResult.state, DispatchBoundary.state, ControllerState.memory]
  | fine => rfl
  | coarseReady => simp [DispatchResult.state, DispatchBoundary.state, ControllerState.memory,
      ControllerMemory.reserve, DispatchAttempt.address]
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    simpa [DispatchResult.prepend, DispatchResult.state, DispatchAttempt.address,
      ControllerMemory.reserve, ControllerMemory.reject, List.append_assoc] using ih

theorem rejected : result.state.memory.rejected = d.rejected ++ result.2.filterMap DispatchAttempt.rejectedAddress := by
  induction h with
  | completed | exhausted => simp [DispatchResult.state, DispatchBoundary.state, ControllerState.memory]
  | fine => simp [DispatchResult.state, DispatchBoundary.state, ControllerState.memory,
      ControllerMemory.reserve, DispatchAttempt.rejectedAddress]
  | coarseReady v vs d hb hc out trace hr hp =>
    simp [DispatchResult.state, DispatchBoundary.state, ControllerState.memory,
      ControllerMemory.reserve, DispatchAttempt.rejectedAddress, hp]
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    simpa [DispatchResult.prepend, DispatchResult.state, DispatchAttempt.rejectedAddress,
      ControllerMemory.reserve, ControllerMemory.reject, hp, List.append_assoc] using ih

end DispatchTrace
end SqrtDiffusion.Algorithm
