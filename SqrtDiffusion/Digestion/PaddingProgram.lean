import SqrtDiffusion.Digestion.PaddingGeometry
import SqrtDiffusion.Algorithm.Execution.ScoreProgram

/-! One analytic Gaussian coordinate is a computation, not a score query. -/

noncomputable section
namespace SqrtDiffusion.Digestion.Padding

open SqrtDiffusion.Algorithm.Execution ScoreProgram
local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

def queryFirst (q : Oracle.ScoreEvaluation (ι := Fin 2)) :
    Oracle.ScoreEvaluation (ι := Fin 1) := ⟨q.time, first q.point⟩

@[simp] theorem queryFirst_variance (q : Oracle.ScoreEvaluation (ι := Fin 2)) :
    (queryFirst q).variance = q.variance := rfl

@[simp] theorem queryFirst_physicalPoint (q : Oracle.ScoreEvaluation (ι := Fin 2)) :
    (queryFirst q).physicalPoint = first q.physicalPoint :=
  (first_smul _ _).symm

def answer (q : Oracle.ScoreEvaluation (ι := Fin 2)) (raw : E[1]) : E[2] :=
  pair raw (-(q.physicalPoint 1)/q.variance)

def eventFirst (e : ScoreEvent (Fin 2)) : ScoreEvent (Fin 1) :=
  (queryFirst e.1, first e.2)

def program : ScoreProgram (Fin 2) (E[2]) → ScoreProgram (Fin 1) (E[1])
  | .done value => .done (first value)
  | .call q next => .call (queryFirst q) (fun raw => program (next (answer q raw)))

/-- Exact point and ordered trace readout under the analytic padded oracle. -/
theorem run_program (s : ℝ → E[1] → E[1]) (P : ScoreProgram (Fin 2) (E[2])) :
    run s (program P) = (first (run (score s) P).1, (run (score s) P).2.map eventFirst) := by
  induction P with
  | done value => rfl
  | call q next ih =>
    simp [program, run, answer, score, eventFirst, ih]

/-- Every structural reply transcript, even for replies other than the actual
learned score, is the projection of a padded transcript of the same length. -/
theorem replies_lift {P : ScoreProgram (Fin 2) (E[2])}
    {y : E[1]} {trace : List (ScoreEvent (Fin 1))}
    (hrun : Replies (program P) y trace) :
    ∃ z trace₂, Replies P z trace₂ ∧ first z = y ∧ trace₂.map eventFirst = trace := by
  induction P generalizing y trace with
  | done x =>
    change Replies (.done (first x)) y trace at hrun
    cases hrun
    exact ⟨x,[],.done x,rfl,rfl⟩
  | call q next ih =>
    change Replies (.call (queryFirst q) (fun raw => program (next (answer q raw)))) y trace at hrun
    cases hrun with
    | call _ _ raw hrest =>
      obtain ⟨z,tr,hr,hz,htr⟩ := ih (answer q raw) hrest
      refine ⟨z,(q,answer q raw)::tr,.call q next (answer q raw) hr,hz,?_⟩
      simp [eventFirst, answer, htr]

end SqrtDiffusion.Digestion.Padding
