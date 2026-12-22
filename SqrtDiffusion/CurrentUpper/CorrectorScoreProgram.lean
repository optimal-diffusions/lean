import SqrtDiffusion.CurrentUpper.ParametrixProgram
import SqrtDiffusion.Corrector.NovemberPhysicalOneScore

/-! Compile each actual bounded-drift instruction to exactly one physical
score evaluation, preserving every branch of the original parametrix program. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Simulation.OneCoin SqrtDiffusion.Corrector.November
open SqrtDiffusion.Algorithm.Execution

def compileClippedDrift {d : ℕ} {A : Type*} (s eta R : ℝ) (force : ℝ → E d) :
    DriftProgram d A → ScoreProgram (Fin d) A
  | .done a => .done a
  | .call t z next => (physicalLearnedResidualProgram s eta R force t z).bind
      (fun raw => compileClippedDrift s eta R force (next raw))

def physicalDriftTraceEvent {d : ℕ} (s : ℝ) (score : ℝ → E d → E d)
    (e : (ℝ × E d) × E d) : ScoreEvent (Fin d) :=
  let q : SqrtDiffusion.Oracle.ScoreEvaluation (ι:=Fin d):=⟨s+e.1.1,e.1.2⟩
  (q,score q.variance q.physicalPoint)

theorem compileClippedDrift_run {d : ℕ} {A : Type*} (s eta R : ℝ) (force : ℝ → E d)
    (score : ℝ → E d → E d) (program : DriftProgram d A) :
    let g:=clipField R (scoreResidual eta force (fun u y => SqrtDiffusion.Oracle.normalizedField score (s+u) y))
    ScoreProgram.run score (compileClippedDrift s eta R force program)=
      ((DriftProgram.run g program).1,(DriftProgram.run g program).2.map (physicalDriftTraceEvent s score)) := by
  intro g
  induction program with
  | done a => rfl
  | call t z next ih =>
    have hs : ScoreProgram.run score (physicalLearnedResidualProgram s eta R force t z)=
        (g t z,[physicalDriftTraceEvent s score ((t,z),g t z)]):=rfl
    simp only [compileClippedDrift,ScoreProgram.run_bind,hs,ih,DriftProgram.run,List.map_cons,List.singleton_append]

theorem compileClippedDrift_exactCalls {d n : ℕ} {A : Type*} (s eta R : ℝ) (force : ℝ → E d)
    {program : DriftProgram d A} (h : DriftProgram.ExactCalls n program) :
    ScoreProgram.ExactCalls n (compileClippedDrift s eta R force program) := by
  induction h with
  | done a => exact .done a
  | @call n t z next hn ih =>
    simpa only [compileClippedDrift,Nat.add_comm] using
      (physicalLearnedResidualProgram_exactCalls s eta R force t z).bind
        (fun raw => compileClippedDrift s eta R force (next raw)) ih

def ScorePanelLegal {d : ℕ} {A : Type*} (s H : ℝ) : ScoreProgram (Fin d) A → Prop
  | .done _ => True
  | .call q next => q.time∈Icc s (s+H) ∧ ∀ raw,ScorePanelLegal s H (next raw)

theorem compileClippedDrift_legal {d : ℕ} {A : Type*} (s eta R H : ℝ) (force : ℝ → E d)
    {program : DriftProgram d A} (h : DriftProgram.Legal H program) :
    ScorePanelLegal s H (compileClippedDrift s eta R force program) := by
  induction program with
  | done a => trivial
  | call t z next ih =>
    change s+t∈Icc s (s+H) ∧ _
    exact ⟨⟨by linarith only [h.1.1],by linarith only [h.1.2]⟩,
      fun raw => ih _ (h.2 _)⟩

end SqrtDiffusion.CurrentUpper
