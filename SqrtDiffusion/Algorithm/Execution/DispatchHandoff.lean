import SqrtDiffusion.Algorithm.Execution.DispatchProvenance
import SqrtDiffusion.Algorithm.Execution.ExactCorrectorInputProperties

/-! # The genuine executed payload feeds the existing corrector-input adapter

These are input/return formulas and individual drift requests, not a simulator.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram Set
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)

namespace DispatchBoundary
variable {schedule shift hx0 hx1}

def correctorHorizon : DispatchBoundary schedule shift hx0 hx1 → ℝ
  | .fine v _ _ _ => correctorClock schedule.eta
      ((exactGrid schedule shift hx0 hx1).intervalView v.val).length
  | .coarse a _ _ _ => correctorClock schedule.eta (exactCoarsePrefixCell schedule shift hx0 hx1 a).length
  | _ => 0

def correctorDriftProgram (boundary : DispatchBoundary schedule shift hx0 hx1)
    (sigma : ℝ) (point : ExactControllerValue data) : ScoreProgram (Fin data.d) (ExactControllerValue data) :=
  match boundary with
  | .fine v _ d out => exactFineCorrectorDriftProgram schedule shift hx0 hx1 v d.value out sigma point
  | .coarse a _ d out => exactCoarseCorrectorDriftProgram schedule shift hx0 hx1 a d.value out sigma point
  | _ => .done 0

/-- Evaluating this formula does not produce or claim a sample from a target law. -/
def correctorReturn (boundary : DispatchBoundary schedule shift hx0 hx1)
    (point : ExactControllerValue data) : Option (ExactControllerValue data) :=
  match boundary with
  | .fine v _ d out => some (exactFineCorrectorReturn schedule shift hx0 hx1 v d.value out point)
  | .coarse a _ d out => some (exactCoarseCorrectorReturn schedule shift hx0 hx1 a d.value out point)
  | _ => none

theorem correctorDriftProgram_one_call (boundary : DispatchBoundary schedule shift hx0 hx1)
    (hh : boundary.isHandoff) (hp : boundary.prepared) {sigma : ℝ} (point : ExactControllerValue data)
    (hs : sigma ∈ Icc 0 boundary.correctorHorizon) :
    ExactCalls 1 (boundary.correctorDriftProgram sigma point) := by
  cases boundary with
  | completed | exhausted => exact False.elim hh
  | fine v vs d out => exact exactFineCorrector_one_call schedule shift hx0 hx1 v d.value out point hs
  | coarse a vs d out => exact exactCoarseCorrector_one_call schedule shift hx0 hx1 a d.value out hp point hs

theorem correctorDriftProgram_query_domain (boundary : DispatchBoundary schedule shift hx0 hx1)
    (sigma : ℝ) (point : ExactControllerValue data) {value trace}
    (hr : Replies (boundary.correctorDriftProgram sigma point) value trace)
    (e : ScoreEvent (Fin data.d)) (he : e ∈ trace) :
    e.1.time ∈ Icc schedule.common.uMin schedule.common.uMax ∧ e.1.variance ∈ Icc data.delta schedule.common.T := by
  cases boundary with
  | completed | exhausted => cases hr; simp at he
  | fine v vs d out => exact exactFineCorrector_query_domain schedule shift hx0 hx1 v d.value out sigma point hr e he
  | coarse a vs d out => exact exactCoarseCorrector_query_domain schedule shift hx0 hx1 a d.value out sigma point hr e he

/-- Constructing or passing the already returned data issues no physical instruction. -/
theorem handoff_pure (boundary : DispatchBoundary schedule shift hx0 hx1) :
    ExactCalls 0 (ScoreProgram.done (ι := Fin data.d) boundary) := .done _

end DispatchBoundary

variable (Cstar : ℝ) (N : ℕ) (seeds : DispatchSeedTape schedule shift hx0 hx1)

def DispatchAttempt.FixedScoreOutput (z : ExactControllerValue data)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (r : DispatchAttempt schedule shift hx0 hx1) : Prop :=
  match r with
  | .fine v out => (run score (exactFinePredictorProgram schedule shift hx0 hx1 v z)).1 = out
  | .coarse a out => (run score (exactCoarsePrecorrectorProgram schedule shift hx0 hx1 Cstar a z
      (seeds a).1.1 (seeds a).1.2 (fun i k => (seeds a).2 (i,k)))).1 = out

theorem DispatchTrace.fixedScoreOutput {pending d result trace}
    (h : DispatchTrace schedule shift hx0 hx1 Cstar N seeds pending d result trace)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (ha : ∀ e ∈ trace, e.2 = score e.1.variance e.1.physicalPoint)
    {r : DispatchAttempt schedule shift hx0 hx1} (hr : r ∈ result.2) :
    DispatchAttempt.FixedScoreOutput schedule shift hx0 hx1 Cstar seeds d.value score r := by
  obtain ⟨tr, htr, hsub⟩ := h.realized schedule shift hx0 hx1 Cstar N seeds r hr
  have hraw : ∀ e ∈ tr, e.2 = score e.1.variance e.1.physicalPoint := fun e he => ha e (hsub.subset he)
  cases r with
  | fine v out => exact congrArg Prod.fst (htr.run_eq_of_answers score hraw)
  | coarse a out => exact congrArg Prod.fst (htr.run_eq_of_answers score hraw)

/-- The exact cache/array used by the corrector adapter belongs to the actual reached local run. -/
theorem dispatchProgram_handoff_fixedScoreOutput (pending : List (ExactPotentialAddress schedule shift hx0 hx1))
    (d : ExactControllerMemory schedule shift hx0 hx1)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    {r : DispatchAttempt schedule shift hx0 hx1}
    (hr : (run score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d)).1.1.handoffAttempt = some r) :
    DispatchAttempt.FixedScoreOutput schedule shift hx0 hx1 Cstar seeds d.value score r := by
  have h := dispatchTrace_of_replies schedule shift hx0 hx1 Cstar N seeds
    (run_replies score (dispatchProgram schedule shift hx0 hx1 Cstar N seeds pending d))
  exact h.fixedScoreOutput schedule shift hx0 hx1 Cstar N seeds score (run_answers score _)
    (h.handoff_mem schedule shift hx0 hx1 Cstar N seeds hr)

end SqrtDiffusion.Algorithm
