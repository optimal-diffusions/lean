import SqrtDiffusion.Published20261204.AppendixLProgram
import SqrtDiffusion.Digestion.CountedProgram

/-! The paid branch wrapper in the repository's public CountedSampler interface. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Published20261204
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def appendixLCoinSampler (main aux : CountedSampler d) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : CountedSampler d := by
  let : MeasurableSpace main.Tape := main.tapeMeasurable
  let : MeasurableSpace aux.Tape := aux.tapeMeasurable
  let : IsProbabilityMeasure main.tapeLaw := main.tapeProbability
  let : IsProbabilityMeasure aux.tapeLaw := aux.tapeProbability
  refine {
    Tape := main.Tape ⊕ aux.Tape
    tapeMeasurable := inferInstance
    tapeLaw := paidBranchInput main.tapeLaw aux.tapeLaw θ
    tapeProbability := paidBranchInput_isProbability main.tapeLaw aux.tapeLaw hθ0 hθ1
    program := paidBranchProgram main.program aux.program
    measurableOutput := ?_ }
  intro score hs
  have he : (fun w => (run score (paidBranchProgram main.program aux.program w)).1) =
      Sum.elim (fun w => (run score (main.program w)).1)
        (fun w => (run score (aux.program w)).1) := by
    funext w
    cases w <;> rfl
  rw [he]
  exact (main.measurableOutput score hs).sumElim (aux.measurableOutput score hs)

theorem appendixLCoinSampler_legal (main aux : CountedSampler d) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (δ : ℝ)
    (hm : ∀ w y tr, Replies (main.program w) y tr → ∀ e ∈ tr, δ ≤ e.1.variance)
    (hf : ∀ w y tr, Replies (aux.program w) y tr → ∀ e ∈ tr, δ ≤ e.1.variance) :
    ∀ w y tr, Replies ((appendixLCoinSampler main aux θ hθ0 hθ1).program w) y tr →
      ∀ e ∈ tr, δ ≤ e.1.variance := by
  intro w y tr h
  cases w with
  | inl u => exact hm u y tr h
  | inr v => exact hf v y tr h

/-- The initial coin preserves exact trace-count measurability when both
physical branch counts are measurable. -/
theorem appendixLCoinSampler_count_measurable (main aux : CountedSampler d) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (score : ℝ → V[d] → V[d])
    (hm : @Measurable main.Tape ℕ main.tapeMeasurable _
      (fun w => (run score (main.program w)).2.length))
    (hf : @Measurable aux.Tape ℕ aux.tapeMeasurable _
      (fun w => (run score (aux.program w)).2.length)) :
    let A := appendixLCoinSampler main aux θ hθ0 hθ1
    @Measurable A.Tape ℕ A.tapeMeasurable _
      (fun w => (run score (A.program w)).2.length) := by
  let : MeasurableSpace main.Tape := main.tapeMeasurable
  let : MeasurableSpace aux.Tape := aux.tapeMeasurable
  have he : (fun w => (run score (paidBranchProgram main.program aux.program w)).2.length) =
      Sum.elim (fun w => (run score (main.program w)).2.length)
        (fun w => (run score (aux.program w)).2.length) := by
    funext w
    cases w <;> rfl
  change Measurable (fun w => (run score (paidBranchProgram main.program aux.program w)).2.length)
  rw [he]
  exact hm.sumElim hf

end SqrtDiffusion.Published20261204
