import SqrtDiffusion.Digestion.PaddingProgram

/-! Joint output and raw counted-score semantics for an oracle sampler. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution ScoreProgram

namespace SqrtDiffusion.Digestion

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-- A distribution on algorithm tapes and the raw score program on each
tape. These are selected before the prior or learned oracle is supplied. -/
structure CountedSampler (d : ℕ) where
  Tape : Type
  tapeMeasurable : MeasurableSpace Tape
  tapeLaw : @Measure Tape tapeMeasurable
  tapeProbability : @IsProbabilityMeasure Tape tapeMeasurable tapeLaw
  program : Tape → ScoreProgram (Fin d) (E[d])
  measurableOutput : ∀ (score : ℝ → E[d] → E[d]),
    Measurable (Function.uncurry score) →
      @Measurable Tape (E[d]) tapeMeasurable _ (fun w => (run score (program w)).1)

namespace CountedSampler
variable {d : ℕ} (S : CountedSampler d)

/-- This output law is read from the same instruction tree as the count. -/
def outputLaw (score : ℝ → E[d] → E[d]) : Measure (E[d]) :=
  @Measure.map S.Tape (E[d]) S.tapeMeasurable _ (fun w => (run score (S.program w)).1) S.tapeLaw

theorem outputProbability (score : ℝ → E[d] → E[d]) (h : Measurable (Function.uncurry score)) :
    IsProbabilityMeasure (S.outputLaw score) := by
  let : MeasurableSpace S.Tape := S.tapeMeasurable
  let : IsProbabilityMeasure S.tapeLaw := S.tapeProbability
  exact (Measure.isProbabilityMeasure_map_iff (S.measurableOutput score h).aemeasurable).mpr inferInstance

def project (S₂ : CountedSampler 2) : CountedSampler 1 where
  Tape := S₂.Tape
  tapeMeasurable := S₂.tapeMeasurable
  tapeLaw := S₂.tapeLaw
  tapeProbability := S₂.tapeProbability
  program := fun w => Padding.program (S₂.program w)
  measurableOutput := by
    intro s hs
    have ht := Padding.measurable_first.comp
      (S₂.measurableOutput (Padding.score s) (Padding.measurable_score hs))
    simpa only [Function.comp_def, Padding.run_program] using ht

theorem project_outputLaw (S₂ : CountedSampler 2) (s : ℝ → E[1] → E[1])
    (hs : Measurable (Function.uncurry s)) :
    (project S₂).outputLaw s = (S₂.outputLaw (Padding.score s)).map Padding.first := by
  let : MeasurableSpace S₂.Tape := S₂.tapeMeasurable
  unfold outputLaw
  change S₂.tapeLaw.map (fun w => (run s (Padding.program (S₂.program w))).1) =
    (S₂.tapeLaw.map (fun w => (run (Padding.score s) (S₂.program w)).1)).map Padding.first
  rw [Measure.map_map Padding.measurable_first
    (S₂.measurableOutput (Padding.score s) (Padding.measurable_score hs))]
  congr 1
  funext w
  exact congrArg Prod.fst (Padding.run_program s (S₂.program w))

theorem project_query_bound (S₂ : CountedSampler 2) (Q : ℝ)
    (h : ∀ w y tr, Replies (S₂.program w) y tr → (tr.length:ℝ) ≤ Q) :
    ∀ w y tr, Replies ((project S₂).program w) y tr → (tr.length:ℝ) ≤ Q := by
  intro w y tr hr
  obtain ⟨z,tr₂,hh,_,hid⟩ := Padding.replies_lift hr
  rw [← hid, List.length_map]
  exact h w z tr₂ hh

end CountedSampler

end SqrtDiffusion.Digestion
