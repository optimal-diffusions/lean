import SqrtDiffusion.CurrentMatching.OperationalSampler
import SqrtDiffusion.CurrentMatching.PositiveKernelInverse

/-! The actual counted upper program as one public history policy. Raw
instruction counts, outputs and termination are preserved exactly. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open SqrtDiffusion.Digestion SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.CurrentMatching
open DiffusionLower DiffusionLower.Companion
open DiffusionLower.CurrentManuscript
variable {d : ℕ}

def countedAlgorithm (A : CountedSampler d) (hA : Operational A) :
    letI := A.tapeMeasurable
    Algorithm A.Tape (PositiveQuery d) (Euc d) (Euc d) := by
  let : MeasurableSpace A.Tape := A.tapeMeasurable
  exact PositiveProgram.algorithm A.program (ProgramMeasurability.compiler_adapter _ hA.family)

def countedPolicy (A : CountedSampler d) (hA : Operational A) : PublicPolicy.Policy d := by
  let : MeasurableSpace A.Tape := A.tapeMeasurable
  let : StandardBorelSpace A.Tape := hA.standardBorel
  let : IsProbabilityMeasure A.tapeLaw := A.tapeProbability
  let : Nonempty A.Tape := Measure.nonempty_of_neZero A.tapeLaw
  exact PublicPolicy.ofAlgorithm (countedAlgorithm A hA) A.tapeLaw

instance countedPolicy_markov (A : CountedSampler d) (hA : Operational A) : IsMarkovKernel (countedPolicy A hA) := by
  let : MeasurableSpace A.Tape := A.tapeMeasurable
  let : StandardBorelSpace A.Tape := hA.standardBorel
  let : IsProbabilityMeasure A.tapeLaw := A.tapeProbability
  let : Nonempty A.Tape := Measure.nonempty_of_neZero A.tapeLaw
  unfold countedPolicy
  infer_instance

theorem countedAlgorithm_terminatesOn (A : CountedSampler d) (hA : Operational A)
    {D δ esc : ℝ} (S : Set (Input d D δ esc)) :
    letI := A.tapeMeasurable
    positiveTerminatesOn (countedAlgorithm A hA) A.tapeLaw S := by
  let : MeasurableSpace A.Tape := A.tapeMeasurable
  intro I
  have he : {w | (countedAlgorithm A hA).Halts I.val.positiveOracle w} = Set.univ :=
    Set.eq_univ_of_forall (PositiveProgram.halts A.program (ProgramMeasurability.compiler_adapter _ hA.family) I.val.field)
  rw [he,Set.compl_univ,measure_empty]

theorem countedPolicy_terminatesOn (A : CountedSampler d) (hA : Operational A)
    {D δ esc : ℝ} (S : Set (Input d D δ esc)) : PublicPolicy.terminatesOn (countedPolicy A hA) S := by
  let : MeasurableSpace A.Tape := A.tapeMeasurable
  let : StandardBorelSpace A.Tape := hA.standardBorel
  let : IsProbabilityMeasure A.tapeLaw := A.tapeProbability
  let : Nonempty A.Tape := Measure.nonempty_of_neZero A.tapeLaw
  exact (PublicPolicy.ofAlgorithm_terminatesOn (countedAlgorithm A hA) A.tapeLaw S).mpr
    (countedAlgorithm_terminatesOn A hA S)

theorem countedPolicy_output (A : CountedSampler d) (hA : Operational A)
    {D δ esc : ℝ} (I : Input d D δ esc) :
    PublicPolicy.output (countedPolicy A hA) I = A.outputLaw I.field := by
  let : MeasurableSpace A.Tape := A.tapeMeasurable
  let : StandardBorelSpace A.Tape := hA.standardBorel
  let : IsProbabilityMeasure A.tapeLaw := A.tapeProbability
  let : Nonempty A.Tape := Measure.nonempty_of_neZero A.tapeLaw
  have hterm := countedAlgorithm_terminatesOn A hA (Set.univ : Set (Input d D δ esc))
  have hout := PublicPolicy.ofAlgorithm_output (countedAlgorithm A hA) A.tapeLaw Set.univ hterm
    ⟨I,Set.mem_univ I⟩
  refine hout.trans ?_
  change A.tapeLaw.map ((countedAlgorithm A hA).result I.positiveOracle) =
    A.tapeLaw.map (fun w => (ScoreProgram.run I.field (A.program w)).1)
  congr 1
  funext w
  exact PositiveProgram.result_eq A.program (ProgramMeasurability.compiler_adapter _ hA.family) I.field w

def countedCountOn (A : CountedSampler d) {D δ esc : ℝ} (S : Set (Input d D δ esc)) : ℝ≥0∞ :=
  letI := A.tapeMeasurable
  ⨆ I : S, ∫⁻ w, ((ScoreProgram.run I.val.field (A.program w)).2.length : ℝ≥0∞) ∂A.tapeLaw

theorem countedPolicy_countOn (A : CountedSampler d) (hA : Operational A)
    {D δ esc : ℝ} (S : Set (Input d D δ esc)) :
    PublicPolicy.countOn (countedPolicy A hA) S = countedCountOn A S := by
  let : MeasurableSpace A.Tape := A.tapeMeasurable
  let : StandardBorelSpace A.Tape := hA.standardBorel
  let : IsProbabilityMeasure A.tapeLaw := A.tapeProbability
  let : Nonempty A.Tape := Measure.nonempty_of_neZero A.tapeLaw
  change PublicPolicy.countOn (PublicPolicy.ofAlgorithm (countedAlgorithm A hA) A.tapeLaw) S = _
  rw [PublicPolicy.ofAlgorithm_countOn]
  unfold positiveCountOn countedCountOn Algorithm.expectedCount
  congr 1
  funext I
  apply lintegral_congr
  intro w
  exact PositiveProgram.queryCount_eq A.program (ProgramMeasurability.compiler_adapter _ hA.family) I.val.field w

end SqrtDiffusion.CurrentMatching
