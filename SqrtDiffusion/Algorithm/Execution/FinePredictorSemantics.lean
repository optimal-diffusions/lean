import SqrtDiffusion.Algorithm.Execution.FinePredictorProgram

/-! # The executed stored predictor equals the existing T4 recurrence -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Mathematical values of one round, used to describe the interpreter's result. -/
def fineRoundValues (previous : FineStored J ι) (j : Fin (J - 1)) : E :=
  (fineNodeQuery hJ s h z m previous j).evaluate score - Real.exp (fineNode hJ s h j - s) • m

def fineRoundEvents (previous : FineStored J ι) : List (ScoreEvent ι) :=
  List.ofFn fun j =>
    let q := fineNodeQuery hJ s h z m previous j
    (q, score q.variance q.physicalPoint)

theorem run_fineRoundProgram (previous : FineStored J ι) :
    run score (fineRoundProgram hJ s h z m previous) =
      (some (fillFineNodes (fineRoundValues hJ s h z m score previous)),
        fineRoundEvents hJ s h z m score previous) := by
  simp only [fineRoundProgram, run_map, run_sequence, run_normalizedAsk]
  change (some (fillFineNodes _), (List.ofFn (fun j : Fin (J - 1) =>
    [(fineNodeQuery hJ s h z m previous j,
      score (fineNodeQuery hJ s h z m previous j).variance
        (fineNodeQuery hJ s h z m previous j).physicalPoint)])).flatten) = _
  congr 1
  simp [fineRoundEvents, List.ofFn_eq_map, ← List.flatMap_def, ← List.map_eq_flatMap]

/-- Pure denotation for proof and measurability; it is not an extra executable call. -/
def fineStoredRecurrence : ℕ → FineStored J ι
  | 0 => none
  | K + 1 => some (fillFineNodes (fineRoundValues hJ s h z m score (fineStoredRecurrence K)))

theorem run_fineIterations_value (K : ℕ) :
    (run score (fineIterationsProgram hJ s h z m K)).1 =
      fineStoredRecurrence hJ s h z m score K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [fineIterationsProgram, run_bind, run_fineRoundProgram, fineStoredRecurrence, ih]

theorem fineRoundValues_eq_samples (previous : FineStored J ι) :
    fineRoundValues hJ s h z m score previous = fun j =>
      directFineSamples hJ s h m (Oracle.normalizedField score)
        (fineStoredEval hJ s h z m previous) (fineFreshIndex hJ j) := rfl

theorem fineRound_full_samples (previous : FineStored J ι)
    (hm : m = Oracle.normalizedField score s z) :
    fillFineNodes (fineRoundValues hJ s h z m score previous) =
      directFineSamples hJ s h m (Oracle.normalizedField score)
        (fineStoredEval hJ s h z m previous) := by
  rw [fineRoundValues_eq_samples]
  apply fillFineNodes_eq hJ
  rw [hm]
  exact directFineSamples_first hJ s h z (Oracle.normalizedField score)
    (fineStoredEval hJ s h z (Oracle.normalizedField score s z) previous)
    (fineStoredEval_self _ _ _ _ _ _)

theorem fineStoredRecurrence_eq_picard (K : ℕ) (hm : m = Oracle.normalizedField score s z) :
    fineStoredEval hJ s h z m (fineStoredRecurrence hJ s h z m score K) =
      directFinePicard hJ s h z m (Oracle.normalizedField score) K := by
  induction K with
  | zero => funext u; simp [fineStoredRecurrence, directFinePicard]
  | succ K ih =>
    funext u
    simp only [fineStoredRecurrence, fineStoredEval, fineRound_full_samples hJ s h z m score _ hm]
    rw [ih]
    rfl

/-- The interpreter actually obtains the cache from its first score instruction. -/
theorem run_finePredictor_value (K : ℕ) :
    (run score (finePredictorProgram hJ s h z K)).1 =
      (Oracle.normalizedField score s z,
        fineStoredRecurrence hJ s h z (Oracle.normalizedField score s z) score K) := by
  simp only [finePredictorProgram, run_bind, run_normalizedAsk, run_map, run_fineIterations_value]
  rfl

theorem run_finePredictor_cache (K : ℕ) :
    (run score (finePredictorProgram hJ s h z K)).1.1 = Oracle.normalizedField score s z := by
  rw [run_finePredictor_value]

theorem run_finePredictor_curve (K : ℕ) (u : ℝ) :
    let result := (run score (finePredictorProgram hJ s h z K)).1
    fineStoredEval hJ s h z result.1 result.2 u =
      directFinePicard hJ s h z (Oracle.normalizedField score s z) (Oracle.normalizedField score) K u := by
  rw [run_finePredictor_value]
  exact congrFun (fineStoredRecurrence_eq_picard hJ s h z _ score K rfl) u

theorem run_finePredictor_source (u : ℝ) :
    let result := (run score (finePredictorProgram hJ s h z J)).1
    fineStoredEval hJ s h z result.1 result.2 u =
      directFineFieldPredictor hJ s h z (Oracle.normalizedField score) u :=
  run_finePredictor_curve hJ s h z score J u

end SqrtDiffusion.Algorithm.Execution
