import SqrtDiffusion.Algorithm.Execution.InitializationBudget
import SqrtDiffusion.Algorithm.Execution.ScoreProgram
import Mathlib.Probability.Independence.Basic

/-! # Genuine initial value/shift law and the score-free controller constructor -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory InformationTheory Execution ScoreProgram Set
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data)

/-- The one original shift is independent of the supplied initial value. -/
def initializationShiftLaw (ρ : Measure (ExactControllerValue data)) :
    Measure (ExactControllerValue data × ℝ) := ρ.prod (shiftLaw schedule.hC)

instance initializationShiftLaw_probability (ρ : Measure (ExactControllerValue data))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (initializationShiftLaw schedule ρ) := by
  let := shiftLaw_isProbabilityMeasure schedule.hC_pos
  unfold initializationShiftLaw
  infer_instance

def implementationInitializationLaw : Measure (ExactControllerValue data × ℝ) :=
  initializationShiftLaw schedule (stdGaussian (ExactControllerValue data))

def comparisonInitializationLaw (μ : Measure (ExactControllerValue data)) :
    Measure (ExactControllerValue data × ℝ) :=
  initializationShiftLaw schedule (Channel.outputLaw μ schedule.common.uMin)

instance implementationInitializationLaw_probability :
    IsProbabilityMeasure (implementationInitializationLaw schedule) := by
  unfold implementationInitializationLaw
  infer_instance

instance comparisonInitializationLaw_probability (μ : Measure (ExactControllerValue data))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (comparisonInitializationLaw schedule μ) := by
  unfold comparisonInitializationLaw
  infer_instance

theorem initializationShiftLaw_value (ρ : Measure (ExactControllerValue data))
    [IsProbabilityMeasure ρ] :
    MeasurePreserving (Prod.fst : ExactControllerValue data × ℝ → ExactControllerValue data)
      (initializationShiftLaw schedule ρ) ρ := by
  let := shiftLaw_isProbabilityMeasure schedule.hC_pos
  exact measurePreserving_fst

theorem initializationShiftLaw_shift (ρ : Measure (ExactControllerValue data))
    [IsProbabilityMeasure ρ] :
    MeasurePreserving (Prod.snd : ExactControllerValue data × ℝ → ℝ)
      (initializationShiftLaw schedule ρ) (shiftLaw schedule.hC) := by
  let := shiftLaw_isProbabilityMeasure schedule.hC_pos
  exact measurePreserving_snd

theorem initializationShiftLaw_independent (ρ : Measure (ExactControllerValue data))
    [IsProbabilityMeasure ρ] :
    IndepFun (Prod.fst : ExactControllerValue data × ℝ → ExactControllerValue data) Prod.snd
      (initializationShiftLaw schedule ρ) := by
  let := shiftLaw_isProbabilityMeasure schedule.hC_pos
  exact indepFun_prod measurable_id measurable_id

theorem initializationShiftLaw_shift_mem (ρ : Measure (ExactControllerValue data))
    [IsProbabilityMeasure ρ] :
    ∀ᵐ q ∂initializationShiftLaw schedule ρ, q.2 ∈ Icc 0 schedule.hC := by
  exact (initializationShiftLaw_shift schedule ρ).quasiMeasurePreserving.ae (shiftLaw_ae_mem schedule.hC)

theorem initializationShiftLaw_klDiv (P Q : Measure (ExactControllerValue data))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (initializationShiftLaw schedule P) (initializationShiftLaw schedule Q) = klDiv P Q := by
  let := shiftLaw_isProbabilityMeasure schedule.hC_pos
  exact initialization_klDiv_prod P Q (shiftLaw schedule.hC)

theorem initializationLaw_klDiv_le (μ : Measure (ExactControllerValue data))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hm : ∫ z, ‖z‖^2 ∂μ ≤ (data.d : ℝ)) :
    klDiv (comparisonInitializationLaw schedule μ) (implementationInitializationLaw schedule) ≤
      ENNReal.ofReal schedule.common.initializationBudget := by
  rw [comparisonInitializationLaw, implementationInitializationLaw, initializationShiftLaw_klDiv]
  exact @klDiv_initialization_le schedule.common μ ‹IsProbabilityMeasure μ› hμ hm

variable (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ schedule.hC) (z : ExactControllerValue data)

/-- Initialization consumes the already drawn raw value; it issues no score query. -/
def exactInitializationProgram : ScoreProgram (Fin data.d) (ExactControllerState schedule x hx0 hx1) :=
  .done (exactControllerInitial schedule x hx0 hx1 z)

theorem exactInitializationProgram_calls :
    ExactCalls 0 (exactInitializationProgram schedule x hx0 hx1 z) := .done _

theorem exactInitializationProgram_run (score : ℝ → ExactControllerValue data → ExactControllerValue data) :
    run score (exactInitializationProgram schedule x hx0 hx1 z) =
      (exactControllerInitial schedule x hx0 hx1 z, []) := rfl

theorem exactInitializationProgram_replies (out : ExactControllerState schedule x hx0 hx1)
    (trace : List (ScoreEvent (Fin data.d))) :
    Replies (exactInitializationProgram schedule x hx0 hx1 z) out trace ↔
      out = exactControllerInitial schedule x hx0 hx1 z ∧ trace = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .done _

/-- All source initialization fields and the original pending partition are literal. -/
theorem exactInitializationProgram_fields :
    let initial := exactControllerInitial schedule x hx0 hx1 z
    initial.memory.time = schedule.common.uMin ∧ initial.memory.value = z ∧
      initial.memory.reserved = 0 ∧ initial.memory.requested = [] ∧
      initial.memory.accepted = [] ∧ initial.memory.rejected = [] ∧
      initial.pending.map (exactGrid schedule x hx0 hx1).intervalView =
        exactInitialPartition schedule x hx0 hx1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, exactController_initial_partition schedule x hx0 hx1 z⟩

end SqrtDiffusion.Algorithm
