import SqrtDiffusion.Algorithm.Execution.FinePredictorSemantics

/-! # Chronological physical query trace of the actual fine predictor -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem run_fineIterations_trace (K : ℕ) :
    (run score (fineIterationsProgram hJ s h z m K)).2 =
      (List.ofFn fun k : Fin K => fineRoundEvents hJ s h z m score
        (fineStoredRecurrence hJ s h z m score k)).flatten := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [fineIterationsProgram, run_bind, run_fineRoundProgram, run_fineIterations_value]
    rw [ih, List.ofFn_succ_last]
    simp

/-- One semantic query at a noncached node of the previous T4 iterate. -/
def finePicardQuery (k : ℕ) (j : Fin (J - 1)) : Oracle.ScoreEvaluation (ι := ι) :=
  ⟨fineNode hJ s h j, directFinePicard hJ s h z m (Oracle.normalizedField score) k
    (fineNode hJ s h j)⟩

theorem fineNodeQuery_recurrence (K : ℕ) (j : Fin (J - 1))
    (hm : m = Oracle.normalizedField score s z) :
    fineNodeQuery hJ s h z m (fineStoredRecurrence hJ s h z m score K) j =
      finePicardQuery hJ s h z m score K j := by
  unfold fineNodeQuery finePicardQuery
  rw [fineStoredRecurrence_eq_picard hJ s h z m score K hm]

/-- Exact raw-score events, with rounds and fresh nodes in source order. -/
theorem run_finePredictor_trace (K : ℕ) :
    (run score (finePredictorProgram hJ s h z K)).2 =
      ((⟨s, z⟩ : Oracle.ScoreEvaluation (ι := ι)),
        score (Oracle.noiseVariance s) (Oracle.noiseScale s • z)) ::
      (List.ofFn fun k : Fin K => List.ofFn fun j : Fin (J - 1) =>
        let q := finePicardQuery hJ s h z (Oracle.normalizedField score s z) score k j
        (q, score q.variance q.physicalPoint)).flatten := by
  simp only [finePredictorProgram, run_bind, run_normalizedAsk, run_map]
  change _ :: (run score (fineIterationsProgram hJ s h z (Oracle.normalizedField score s z) K)).2 = _
  rw [run_fineIterations_trace]
  congr 1
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext k
  unfold fineRoundEvents
  apply congrArg List.ofFn
  funext j
  rw [fineNodeQuery_recurrence hJ s h z _ score k j rfl]

/-- The query projection records exactly the cache followed by fresh-node rows. -/
theorem run_finePredictor_queries (K : ℕ) :
    ((run score (finePredictorProgram hJ s h z K)).2.map Prod.fst) =
      (⟨s, z⟩ : Oracle.ScoreEvaluation (ι := ι)) ::
      (List.ofFn fun k : Fin K => List.ofFn fun j : Fin (J - 1) =>
        finePicardQuery hJ s h z (Oracle.normalizedField score s z) score k j).flatten := by
  rw [run_finePredictor_trace]
  simp only [List.map_cons, List.map_flatten, List.map_ofFn, Function.comp_def]

theorem run_finePredictor_answers (K : ℕ) :
    ∀ e ∈ (run score (finePredictorProgram hJ s h z K)).2,
      e.2 = score e.1.variance e.1.physicalPoint := run_answers score _

/-- Reading stored curves at any finite collection of locations is pure. -/
theorem stored_read_no_calls (stored : FineStored J ι) (locations : List ℝ) :
    (run score (.done (locations.map (fineStoredEval hJ s h z m stored)) :
      ScoreProgram ι (List E))).2 = [] := rfl

end SqrtDiffusion.Algorithm.Execution
