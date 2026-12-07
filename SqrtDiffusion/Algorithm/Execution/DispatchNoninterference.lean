import SqrtDiffusion.Algorithm.Execution.DispatchBounded

/-! # Only actually reached coarse addresses can affect the complete returned execution -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds seeds' : DispatchSeedTape schedule shift hx0 hx1)
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "asCoarse" => ShiftedGrid.testedCoarse (exactGrid schedule shift hx0 hx1) schedule.hF_pos (by decide : 1 ≤ 3)

/-- No unvisited seed entry is a premise in the operational replay. -/
theorem DispatchTrace.changeSeeds {pending d result trace}
    (h : DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace)
    (hagree : ∀ a ∈ result.2.filterMap DispatchAttempt.coarseAddress, seeds' a = seeds a) :
    DispatchTrace schedule shift hx0 hx1 Cstar N seeds' pending d result trace := by
  induction h with
  | completed d => exact .completed d
  | exhausted v vs d hb => exact .exhausted v vs d hb
  | fine v vs d hb hf out trace hr => exact .fine v vs d hb hf out trace hr
  | coarseReady v vs d hb hc out trace hr hp =>
    have he := hagree (asCoarse v hc) (by simp [DispatchAttempt.coarseAddress])
    apply DispatchTrace.coarseReady v vs d hb hc out trace _ hp
    simpa only [he] using hr
  | coarseReject v vs d hb hc out t₀ result t₁ hr hp rest ih =>
    have he := hagree (asCoarse v hc) (by simp [DispatchResult.prepend, DispatchAttempt.coarseAddress])
    refine DispatchTrace.coarseReject v vs d hb hc out t₀ result t₁ ?_ hp ?_
    · simpa only [he] using hr
    · apply ih
      intro a ha
      exact hagree a (by simp [DispatchResult.prepend, DispatchAttempt.coarseAddress, ha])

theorem dispatchProgram_replies_changeSeeds {pending d result trace}
    (h : Replies (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) result trace)
    (hagree : ∀ a ∈ result.2.filterMap DispatchAttempt.coarseAddress, seeds' a = seeds a) :
    Replies (dispatchProgram schedule shift hx0 hx1 Cstar N seeds' pending d) result trace :=
  ((dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N seeds h).changeSeeds
    schedule shift hx0 hx1 Cstar N seeds seeds' hagree).replies schedule shift hx0 hx1 Cstar N seeds'

theorem dispatchProgram_run_changeSeeds (pending : List (ExactPotentialAddress schedule shift hx0 hx1))
    (d : ExactControllerMemory schedule shift hx0 hx1)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (hagree : ∀ a ∈ (run score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d)).1.2.filterMap
      DispatchAttempt.coarseAddress, seeds' a = seeds a) :
    run score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds' pending d) =
      run score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) := by
  have h := dispatchProgram_replies_changeSeeds schedule shift hx0 hx1 Cstar N seeds seeds'
    (run_replies score _) hagree
  exact h.run_eq_of_answers score (run_answers score _)

end SqrtDiffusion.Algorithm
