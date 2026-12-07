import SqrtDiffusion.Algorithm.Execution.DispatchHandoff
import SqrtDiffusion.Algorithm.Execution.DispatchAdministrative
import SqrtDiffusion.Algorithm.Execution.DispatchNoninterference

/-! # Source-facing executed pre-corrector, with all physical-count calibration discharged -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)

/-- The actual interpreter provides a finite, complete physical execution and source replay. -/
theorem dispatchProgram_completed (pending : List (ExactPotentialAddress schedule shift hx0 hx1))
    (d : ExactControllerMemory schedule shift hx0 hx1)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data) :
    ∃ result trace, run score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) = (result, trace) ∧
      Replies (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d) result trace ∧
      trace.length = (result.2.map DispatchAttempt.cost).sum ∧
      trace.length ≤ result.2.length * dispatchCoarseCost schedule.common.J ∧
      result.1.prepared := by
  let p := dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d
  have ht := dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N seeds (run_replies score p)
  exact ⟨_, _, rfl, run_replies score p, ht.exact_cost schedule shift hx0 hx1 Cstar N seeds,
    ht.cost_le schedule shift hx0 hx1 Cstar N seeds, ht.prepared schedule shift hx0 hx1 Cstar N seeds⟩

/-- Every initialized physical run at W reaches prepared input, not a completed sample. -/
theorem initialDispatchProgram_run_at_W (hc : Parameters.PrecorrectorCalibration c)
    (z : ExactControllerValue data) (score : ℝ → ExactControllerValue data → ExactControllerValue data) :
    let r := run score (initialDispatchProgram schedule shift hx0 hx1 Cstar schedule.common.W seeds z)
    r.1.1.isHandoff ∧ r.1.1.prepared ∧ r.2.length ≤ schedule.common.W := by
  let p := initialDispatchProgram schedule shift hx0 hx1 Cstar schedule.common.W seeds z
  have hh := initialDispatchProgram_handoff schedule shift hx0 hx1 Cstar schedule.common.W seeds hc le_rfl z
    (run_replies score p)
  exact ⟨hh.1, hh.2, initialDispatchProgram_replies_cap schedule shift hx0 hx1 Cstar schedule.common.W seeds
    hc z (run_replies score p)⟩

/-- The address is selected by actual execution; its time guard is a consequence. -/
theorem initialDispatchProgram_actual_time (z : ExactControllerValue data)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    {r : DispatchAttempt schedule shift hx0 hx1}
    (hr : (run score (initialDispatchProgram schedule shift hx0 hx1 Cstar N seeds z)).1.1.handoffAttempt = some r) :
    ((exactGrid schedule shift hx0 hx1).intervalView r.address).left = schedule.common.uMin :=
  initialDispatchProgram_handoff_left schedule shift hx0 hx1 Cstar N seeds z (run_replies score _) hr

end SqrtDiffusion.Algorithm
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram

/-- All constants are selected before arbitrary problem data and physical replies. -/
theorem calibratedInitialDispatch_handoff_cap (earlier : Parameters.Constants) (data : Parameters.ProblemData)
    (schedule : Parameters.ExactSchedule (Parameters.calibratePrecorrector earlier) data)
    (shift : ℝ) (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
    (Cstar : ℝ) (seeds : DispatchSeedTape schedule shift hx0 hx1) (z : ExactControllerValue data)
    {result trace}
    (h : Replies (initialDispatchProgram schedule shift hx0 hx1 Cstar schedule.common.W seeds z) result trace) :
    result.1.isHandoff ∧ result.1.prepared ∧ trace.length ≤ schedule.common.W := by
  have hc := Parameters.calibratePrecorrector_calibrated earlier
  have hh := initialDispatchProgram_handoff schedule shift hx0 hx1 Cstar schedule.common.W seeds hc le_rfl z h
  exact ⟨hh.1, hh.2, initialDispatchProgram_replies_cap schedule shift hx0 hx1 Cstar schedule.common.W seeds hc z h⟩

theorem calibratedInitialDispatch_prefix_cap (earlier : Parameters.Constants) (data : Parameters.ProblemData)
    (schedule : Parameters.ExactSchedule (Parameters.calibratePrecorrector earlier) data)
    (shift : ℝ) (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
    (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1) (z : ExactControllerValue data)
    {trace tail}
    (h : Prefix (initialDispatchProgram schedule shift hx0 hx1 Cstar N seeds z) trace tail) : trace.length ≤ N :=
  initialDispatchProgram_prefix_cap schedule shift hx0 hx1 Cstar N seeds
    (Parameters.calibratePrecorrector_calibrated earlier) z h

end SqrtDiffusion.Algorithm
