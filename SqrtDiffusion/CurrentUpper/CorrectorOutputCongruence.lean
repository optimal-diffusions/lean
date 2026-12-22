import SqrtDiffusion.CurrentUpper.CorrectorPhysicalLaw
import SqrtDiffusion.CurrentUpper.ParametrixIntervalAccess

/-! The physical score program and its actual output law depend only on
the reference mean at source times, with the same implemented force. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution

theorem correctorScoreProgram_congr_interval (d n : ℕ) (s eta R H : ℝ) (hH : 0≤H)
    (gamma gamma' force : ℝ → E d) (he : EqOn gamma gamma' (Icc (0:ℝ) H)) (seed : Seed d n) :
    correctorScoreProgram d n s eta R H gamma force seed=
      correctorScoreProgram d n s eta R H gamma' force seed := by
  unfold correctorScoreProgram
  rw [parametrixProgram_congr_interval d n eta eta H hH gamma gamma' he seed]

theorem correctorScoreProbability_congr_interval (d n : ℕ) (s eta R H : ℝ) (hH : 0≤H)
    (gamma gamma' : ℝ → E d) (hg : Measurable gamma) (hg' : Measurable gamma')
    (he : EqOn gamma gamma' (Icc (0:ℝ) H)) (force : ℝ → E d) (hf : Measurable force)
    (score : ℝ → E d → E d) (hs : Measurable (Function.uncurry score)) :
    (correctorScoreProbability d n s eta R H hH gamma hg force hf score hs : Measure (E d))=
      (correctorScoreProbability d n s eta R H hH gamma' hg' force hf score hs : Measure (E d)) := by
  apply Measure.map_congr
  exact .of_forall fun seed => congrArg (fun program => (ScoreProgram.run score program).1)
    (correctorScoreProgram_congr_interval d n s eta R H hH gamma gamma' force he seed)

end SqrtDiffusion.CurrentUpper
