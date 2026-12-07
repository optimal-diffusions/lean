import SqrtDiffusion.Algorithm.Execution.CoarseStoredCurve
import SqrtDiffusion.Algorithm.Execution.ExactMomentProgram

/-! # The executed coarse arrays equal T4's actual direct Picard recurrence -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

def coarseRoundValues (previous : CoarseStored J ι) (i j : Fin J) : E :=
  (coarseNodeQuery hJ s h z m previous i j).evaluate score -
    Real.exp (coarseNode hJ s h i j - s) • m

def coarseRoundEvents (previous : CoarseStored J ι) : List (ScoreEvent ι) :=
  (List.ofFn fun i => List.ofFn fun j => scoreEvent score (coarseNodeQuery hJ s h z m previous i j)).flatten

theorem run_coarseRoundProgram (previous : CoarseStored J ι) :
    run score (coarseRoundProgram hJ s h z m previous) =
      (coarseRoundValues hJ s h z m score previous, coarseRoundEvents hJ s h z m score previous) := by
  simp only [coarseRoundProgram, run_sequence, run_map, run_normalizedAsk]
  congr 1
  simp [coarseRoundEvents, scoreEvent, List.ofFn_eq_map, ← List.flatMap_def, ← List.map_eq_flatMap]

/-- A pure proof denotation, never an extra execution of future rejected rounds. -/
def coarseStoredRecurrence : ℕ → CoarseStored J ι
  | 0 => none
  | K + 1 => some (coarseRoundValues hJ s h z m score (coarseStoredRecurrence K))

theorem run_coarseIterations_value (K : ℕ) :
    (run score (coarseIterationsProgram hJ s h z m K)).1 =
      coarseStoredRecurrence hJ s h z m score K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [coarseIterationsProgram, run_bind, run_map, run_coarseRoundProgram, coarseStoredRecurrence, ih]

theorem coarseRoundValues_eq_samples (previous : CoarseStored J ι) :
    coarseRoundValues hJ s h z m score previous = directCoarseSamples hJ s h m
      (Oracle.normalizedField score) (coarseStoredEval hJ s h z m previous) := rfl

theorem coarseStoredRecurrence_eq_picard (K : ℕ) :
    coarseStoredEval hJ s h z m (coarseStoredRecurrence hJ s h z m score K) =
      directCoarsePicard hJ s h z m (Oracle.normalizedField score) K := by
  induction K with
  | zero => funext u; simp [coarseStoredRecurrence, directCoarsePicard]
  | succ K ih =>
    funext u
    simp only [coarseStoredRecurrence, coarseStoredEval, coarseRoundValues_eq_samples]
    rw [ih]
    rfl

theorem run_coarseIterations_curve (K : ℕ) (u : ℝ) :
    coarseStoredEval hJ s h z m (run score (coarseIterationsProgram hJ s h z m K)).1 u =
      directCoarsePicard hJ s h z m (Oracle.normalizedField score) K u := by
  rw [run_coarseIterations_value]
  exact congrFun (coarseStoredRecurrence_eq_picard hJ s h z m score K) u

theorem run_coarseIterations_source (u : ℝ) :
    coarseStoredEval hJ s h z (Oracle.normalizedField score s z)
      (run score (coarseIterationsProgram hJ s h z (Oracle.normalizedField score s z) J)).1 u =
      directCoarseFieldPredictor hJ s h z (Oracle.normalizedField score) u :=
  run_coarseIterations_curve hJ s h z _ score J u

end SqrtDiffusion.Algorithm.Execution
