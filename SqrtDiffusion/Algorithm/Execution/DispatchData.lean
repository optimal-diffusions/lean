import SqrtDiffusion.Algorithm.Execution.DispatchCalibration
import SqrtDiffusion.Algorithm.Execution.ExactFinePredictorExecution

/-! # Ordinary records at the exact pre-corrector execution boundary

A handoff remains an awaiting controller state; no corrected sample is supplied.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)

abbrev DispatchSeedTape := ExactCoarsePrefixAddress schedule shift hx0 hx1 →
  CoarseSeed schedule.common.J (Fin data.d)

inductive DispatchAttempt where
  | fine (address : ExactFinePredictorAddress schedule shift hx0 hx1)
      (out : ExactControllerValue data × FineStored schedule.common.J (Fin data.d))
  | coarse (address : ExactCoarsePrefixAddress schedule shift hx0 hx1)
      (out : CoarsePreparedResult schedule.common.J (Fin data.d))

inductive DispatchBoundary where
  | completed (memory : ExactControllerMemory schedule shift hx0 hx1)
  | exhausted (address : ExactPotentialAddress schedule shift hx0 hx1)
      (tail : List (ExactPotentialAddress schedule shift hx0 hx1))
      (memory : ExactControllerMemory schedule shift hx0 hx1)
  | fine (address : ExactFinePredictorAddress schedule shift hx0 hx1)
      (tail : List (ExactPotentialAddress schedule shift hx0 hx1))
      (memory : ExactControllerMemory schedule shift hx0 hx1)
      (out : ExactControllerValue data × FineStored schedule.common.J (Fin data.d))
  | coarse (address : ExactCoarsePrefixAddress schedule shift hx0 hx1)
      (tail : List (ExactPotentialAddress schedule shift hx0 hx1))
      (memory : ExactControllerMemory schedule shift hx0 hx1)
      (out : CoarsePreparedResult schedule.common.J (Fin data.d))

abbrev DispatchResult := DispatchBoundary schedule shift hx0 hx1 ×
  List (DispatchAttempt schedule shift hx0 hx1)

namespace DispatchAttempt
variable {schedule shift hx0 hx1}
def address : DispatchAttempt schedule shift hx0 hx1 → ExactPotentialAddress schedule shift hx0 hx1
  | .fine v _ => v.val
  | .coarse a _ => (exactGrid schedule shift hx0 hx1).coarseInclusion a

def cost : DispatchAttempt schedule shift hx0 hx1 → ℕ
  | .fine _ _ => dispatchFineCost schedule.common.J
  | .coarse _ out => out.1.queryCount + coarseRecordsCost out.2.2.2.2

def coarseAddress : DispatchAttempt schedule shift hx0 hx1 →
    Option (ExactCoarsePrefixAddress schedule shift hx0 hx1)
  | .fine _ _ => none
  | .coarse a _ => some a

def rejectedAddress : DispatchAttempt schedule shift hx0 hx1 →
    Option (ExactCoarsePrefixAddress schedule shift hx0 hx1)
  | .fine _ _ => none
  | .coarse a out => if out.2.2.1 then none else some a
end DispatchAttempt

namespace DispatchBoundary
variable {schedule shift hx0 hx1}
def state : DispatchBoundary schedule shift hx0 hx1 → ExactControllerState schedule shift hx0 hx1
  | .completed d => .completed d
  | .exhausted v vs d => .exhausted v vs d
  | .fine v vs d _ => .fine v.val vs d
  | .coarse a vs d _ => .coarse a vs d

def isHandoff : DispatchBoundary schedule shift hx0 hx1 → Prop
  | .fine .. | .coarse .. => True
  | _ => False

/-- The actual program will prove this for returned coarse data. -/
def prepared : DispatchBoundary schedule shift hx0 hx1 → Prop
  | .coarse _ _ _ out => out.2.2.1 = true
  | _ => True
end DispatchBoundary

namespace DispatchResult
variable {schedule shift hx0 hx1}
def state (r : DispatchResult schedule shift hx0 hx1) : ExactControllerState schedule shift hx0 hx1 := r.1.state

def prepend (a : DispatchAttempt schedule shift hx0 hx1) (r : DispatchResult schedule shift hx0 hx1) :
    DispatchResult schedule shift hx0 hx1 := (r.1, a :: r.2)
end DispatchResult

end SqrtDiffusion.Algorithm
