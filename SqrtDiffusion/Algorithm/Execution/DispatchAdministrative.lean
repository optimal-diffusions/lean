import SqrtDiffusion.Algorithm.Execution.DispatchAccounting

/-! # The source replay contains only observations and computed Fail transitions -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "A" => schedule.common.localAllowance

theorem DispatchTrace.administrativeInputs {pending d result trace}
    (h : DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace) :
    ∃ inputs : List (ControllerInput (ExactControllerValue data)),
      (∀ i ∈ inputs, i = .observe ∨ i = .fail) ∧
      controllerReplay schedule.hF_pos (by decide : 1 ≤ 3) A N (.ready pending d) inputs = some result.state := by
  induction h with
  | completed d => exact ⟨[.observe], by simp, rfl⟩
  | exhausted v vs d hb =>
    refine ⟨[.observe], by simp, ?_⟩
    simp only [controllerReplay, controllerNext, controllerDispatch, ite_eq_left hb,
      Option.bind_some, DispatchResult.state, DispatchBoundary.state]
  | fine v vs d hb hf out trace hr =>
    refine ⟨[.observe], by simp, ?_⟩
    simp only [controllerReplay, controllerNext, controllerDispatch, ite_eq_right (not_lt_of_ge hb),
      dite_eq_right (not_lt_of_ge hf), Option.bind_some, DispatchResult.state, DispatchBoundary.state]
  | coarseReady v vs d hb hc out trace hr hp =>
    refine ⟨[.observe], by simp, ?_⟩
    simp only [controllerReplay, controllerNext, controllerDispatch, ite_eq_right (not_lt_of_ge hb),
      dite_eq_left hc, Option.bind_some, DispatchResult.state, DispatchBoundary.state]
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    obtain ⟨inputs, hall, hnext⟩ := ih
    refine ⟨.observe :: .fail :: inputs, ?_, ?_⟩
    · intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | rfl | hi
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact hall i hi
    · simpa only [controllerReplay, controllerNext, controllerDispatch,
        ite_eq_right (not_lt_of_ge hb), dite_eq_left hc, Option.bind_some,
        DispatchResult.prepend, DispatchResult.state] using hnext

end SqrtDiffusion.Algorithm
