import SqrtDiffusion.Algorithm.Execution.DispatchData

/-! # Literal dispatch, real local score code, and rejection-driven left-first retry -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)

/-- This block stops before a corrected endpoint; every failure is computed by real tests. -/
def dispatchProgram (pending : List (ExactPotentialAddress schedule shift hx0 hx1))
    (d : ExactControllerMemory schedule shift hx0 hx1) :
    ScoreProgram (Fin data.d) (DispatchResult schedule shift hx0 hx1) :=
  match pending with
  | [] => .done (.completed d, [])
  | v :: vs =>
    if (N : ℝ) < d.reserved + schedule.common.localAllowance then
      .done (.exhausted v vs d, [])
    else if hc : schedule.hF < ((exactGrid schedule shift hx0 hx1).intervalView v).length then
      let a := (exactGrid schedule shift hx0 hx1).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc
      let charged := d.reserve v schedule.common.localAllowance
      let q := seeds a
      (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar a d.value
        q.1.1 q.1.2 (fun i k => q.2 (i,k))).bind fun out =>
        if out.2.2.1 then .done (.coarse a vs charged out, [.coarse a out])
        else (dispatchProgram ((exactGrid schedule shift hx0 hx1).coarseLeft a ::
          (exactGrid schedule shift hx0 hx1).coarseRight a :: vs) (charged.reject a)).map
            (DispatchResult.prepend (.coarse a out))
    else
      let a : ExactFinePredictorAddress schedule shift hx0 hx1 := ⟨v, le_of_not_gt hc⟩
      (exactFinePredictorProgram schedule shift hx0 hx1 a d.value).map fun out =>
        (.fine a vs (d.reserve v schedule.common.localAllowance) out, [.fine a out])
termination_by (exactGrid schedule shift hx0 hx1).frontierWeight pending
decreasing_by
  have h := (exactGrid schedule shift hx0 hx1).frontierWeight_reject_lt
    ((exactGrid schedule shift hx0 hx1).testedCoarse schedule.hF_pos (by decide : 1 ≤ 3) v hc) vs
  simpa only [testedCoarse_inclusion] using h

/-- Initialization supplies its actual pending partition and zero-reservation memory. -/
def initialDispatchProgram (z : ExactControllerValue data) :
    ScoreProgram (Fin data.d) (DispatchResult schedule shift hx0 hx1) :=
  dispatchProgram schedule shift hx0 hx1 Cstar N seeds
    (exactControllerInitial schedule shift hx0 hx1 z).pending
    (exactControllerInitial schedule shift hx0 hx1 z).memory

end SqrtDiffusion.Algorithm
