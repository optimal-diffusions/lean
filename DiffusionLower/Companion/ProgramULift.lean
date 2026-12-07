import DiffusionLower.Companion.ProgramMixture
import DiffusionLower.Model.Class

/-! # Universe lifts of actual finite-program samplers

A genuine measurable equivalence transports the private seed. Every selector
still replays the same raw answers, with the same actual output and count.
This module supplies infrastructure, not an unconstructed uniform witness.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace DiffusionLower.Companion.ProgramULift
open SqrtDiffusion.Algorithm.Execution
open ProgramMeasurability
universe u v
variable {d : ℕ} {A : Type u} [MeasurableSpace A]

def liftProgram (p : A → ScoreProgramBridge.Program d) : ULift.{v} A → ScoreProgramBridge.Program d :=
  fun seed => p seed.down

def liftLaw (μ : Measure A) : Measure (ULift.{v} A) := μ.map ULift.up

theorem family (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0) :
    FamilyMeasurable (liftProgram.{u,v} p) 0 := hp.precomp MeasurableEquiv.ulift.measurable

theorem liftLaw_probability (μ : Measure A) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (liftLaw.{u,v} μ) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.ulift.symm.measurable.aemeasurable).mpr inferInstance

theorem down_law (μ : Measure A) : (liftLaw.{u,v} μ).map ULift.down = μ := by
  rw [liftLaw, Measure.map_map
    (show Measurable (ULift.down : ULift.{v} A → A) from MeasurableEquiv.ulift.measurable)
    (show Measurable (ULift.up : A → ULift.{v} A) from MeasurableEquiv.ulift.symm.measurable)]
  exact Measure.map_id

def baseAlgorithm (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0) :
    Algorithm A (Query d) (Euc d) (Euc d) :=
  ScoreProgramBridge.algorithm p (compiler_adapter p hp)

def liftedAlgorithm (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0) :
    Algorithm (ULift.{v} A) (Query d) (Euc d) (Euc d) :=
  ScoreProgramBridge.algorithm (liftProgram p) (compiler_adapter _ (family p hp))

/-- Selectors agree even on arbitrary, mutually inconsistent raw answers. -/
theorem query_eq (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (n : ℕ) (seed : ULift.{v} A) (raw : Fin n → Euc d) :
    (liftedAlgorithm p hp).query n seed raw = (baseAlgorithm p hp).query n seed.down raw := rfl

theorem stop_eq (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (n : ℕ) (seed : ULift.{v} A) (raw : Fin n → Euc d) :
    (liftedAlgorithm p hp).stop n seed raw = (baseAlgorithm p hp).stop n seed.down raw := rfl

theorem out_eq (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (n : ℕ) (seed : ULift.{v} A) (raw : Fin n → Euc d) :
    (liftedAlgorithm p hp).out n seed raw = (baseAlgorithm p hp).out n seed.down raw := rfl

theorem halts (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (score : Field d) (seed : ULift.{v} A) :
    (liftedAlgorithm p hp).Halts (Field.onQueries score) seed := ScoreProgramBridge.halts _ _ score seed

theorem result_eq (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (score : Field d) (seed : ULift.{v} A) :
    (liftedAlgorithm p hp).result (Field.onQueries score) seed =
      (baseAlgorithm p hp).result (Field.onQueries score) seed.down := by
  unfold liftedAlgorithm baseAlgorithm
  rw [ScoreProgramBridge.result_eq, ScoreProgramBridge.result_eq]
  rfl

theorem queryCount_eq (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (score : Field d) (seed : ULift.{v} A) :
    (liftedAlgorithm p hp).queryCount (Field.onQueries score) seed =
      (baseAlgorithm p hp).queryCount (Field.onQueries score) seed.down := by
  unfold liftedAlgorithm baseAlgorithm
  rw [ScoreProgramBridge.queryCount_eq, ScoreProgramBridge.queryCount_eq]
  rfl

theorem output_law (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (score : Field d) (hs : Measurable (Function.uncurry score)) (μ : Measure A) :
    (liftLaw.{u,v} μ).map ((liftedAlgorithm p hp).result (Field.onQueries score)) =
      μ.map ((baseAlgorithm p hp).result (Field.onQueries score)) := by
  unfold liftedAlgorithm baseAlgorithm
  rw [ScoreProgramBridge.result_law, ScoreProgramBridge.result_law, liftLaw,
    Measure.map_map (ProgramMixture.measurable_value _ (family p hp) score hs)
      (show Measurable (ULift.up : A → ULift.{v} A) from MeasurableEquiv.ulift.symm.measurable)]
  rfl

theorem expected_count (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (score : Field d) (hs : Measurable (Function.uncurry score)) (μ : Measure A) :
    (∫⁻ seed, (liftedAlgorithm p hp).queryCount (Field.onQueries score) seed ∂liftLaw.{u,v} μ) =
      ∫⁻ seed, (baseAlgorithm p hp).queryCount (Field.onQueries score) seed ∂μ := by
  unfold liftedAlgorithm baseAlgorithm
  rw [ScoreProgramBridge.expected_count, ScoreProgramBridge.expected_count, liftLaw,
    lintegral_map (ProgramMixture.measurable_count _ (family p hp) score hs)
      (show Measurable (ULift.up : A → ULift.{v} A) from MeasurableEquiv.ulift.symm.measurable)]
  rfl

/-- The original oracle-model uniform count is preserved in every seed universe. -/
theorem uniformCount_eq (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (μ : Measure A) (dstar delta esc : ℝ) :
    uniformCount (liftedAlgorithm.{u,v} p hp) (liftLaw μ) dstar delta esc =
      uniformCount (baseAlgorithm p hp) μ dstar delta esc := by
  unfold uniformCount Algorithm.expectedCount
  congr 1
  funext I
  exact expected_count p hp I.field I.field_ok.measurable μ

/-- The target-first KL supremum uses exactly the same original Input class. -/
theorem uniformForwardKL_eq (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (μ : Measure A) (dstar delta esc : ℝ) :
    uniformForwardKL (liftedAlgorithm.{u,v} p hp) (liftLaw μ) dstar delta esc =
      uniformForwardKL (baseAlgorithm p hp) μ dstar delta esc := by
  unfold uniformForwardKL outputLaw
  congr 1
  funext I
  simp only [Input.oracle]
  rw [output_law p hp I.field I.field_ok.measurable μ]

end DiffusionLower.Companion.ProgramULift
