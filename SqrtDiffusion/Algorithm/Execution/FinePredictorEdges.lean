import SqrtDiffusion.Algorithm.Execution.ExactFinePredictorExecution

/-! # Exact execution edges for the cached fine predictor -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Even zero rounds compute the one starting cache; the stored curve is Euler. -/
theorem finePredictor_zero_rounds :
    run score (finePredictorProgram hJ s h z 0) =
      ((Oracle.normalizedField score s z, none),
        [((⟨s, z⟩ : Oracle.ScoreEvaluation (ι := ι)),
          score (Oracle.noiseVariance s) (Oracle.noiseScale s • z))]) := rfl

/-- The smallest permitted node count queries just the right endpoint in each round. -/
theorem fineNode_two (j : Fin (2 - 1)) : fineNode (by decide : 2 ≤ 2) s h j = s + h := by
  have hj : j = 0 := Fin.ext (by omega)
  rw [hj]
  exact lobattoNode_last (by decide) s (s + h)

theorem finePredictor_two_count (K : ℕ) :
    (run score (finePredictorProgram (by decide : 2 ≤ 2) s h z K)).2.length = 1 + K := by
  simpa using finePredictorProgram_run_length (by decide : 2 ≤ 2) s h z K score

/-- Every actual noncached node is after s; there is no repeated left-cache call. -/
theorem finePredictor_fresh_time (hh : 0 < h) (K : ℕ) (j : Fin (J - 1)) :
    s < (finePicardQuery hJ s h z (Oracle.normalizedField score s z) score K j).time :=
  (fineNode_time hJ s h hh j).1

/-- The final fresh node is the exact right endpoint, not an out-of-range look-ahead. -/
theorem fineNode_last :
    fineNode hJ s h ⟨J - 2, by omega⟩ = s + h := by
  unfold fineNode
  have hj : fineFreshIndex hJ ⟨J - 2, by omega⟩ = (⟨J - 1, by omega⟩ : Fin J) :=
    Fin.ext (by simp; omega)
  rw [hj, lobattoNode_last]

omit [Fintype ι] in
/-- Reusing and rescaling an already returned cache has no physical-score instruction. -/
theorem cache_rescale_no_calls (m : E) (u : ℝ) :
    run score (.done (Real.exp (u - s) • m) : ScoreProgram ι E) =
      (Real.exp (u - s) • m, []) := rfl

/-- A zero physical score still produces a real one-call trace. -/
theorem zero_score_cache_count :
    (run (fun _ _ => (0 : E)) (finePredictorProgram hJ s h z 0)).2.length = 1 := rfl

end SqrtDiffusion.Algorithm.Execution
