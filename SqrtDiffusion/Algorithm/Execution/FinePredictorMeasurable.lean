import SqrtDiffusion.Algorithm.Execution.TraceMeasurable

/-! # Measurability of the concrete fixed-parameter predictor

Only the specific finite stored-array computation is treated. Arbitrary program
continuations are not asserted measurable, and time/step parameters stay fixed.
-/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open Predictor ScoreProgram MeasureTheory
open scoped BigOperators
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (hscore : Measurable (Function.uncurry score))
include hscore

/-- Both initial position and stored cache may vary; all pure integration weights are fixed. -/
theorem measurable_finePicard (K : ℕ) (u : ℝ) :
    Measurable (fun p : E × E => directFinePicard hJ s h p.1 p.2 (Oracle.normalizedField score) K u) := by
  have hF := Oracle.measurable_normalizedField hscore
  induction K generalizing u with
  | zero =>
    simp only [directFinePicard, directEulerCurve]
    exact measurable_fst.add (measurable_snd.const_smul (Real.exp (u - s) - 1))
  | succ K ih =>
    have hnode (j : Fin J) : Measurable (fun p : E × E =>
        directFineSamples hJ s h p.2 (Oracle.normalizedField score)
          (directFinePicard hJ s h p.1 p.2 (Oracle.normalizedField score) K) j) := by
      exact (hF.comp (measurable_const.prodMk (ih _))).sub
        (measurable_snd.const_smul (Real.exp (lobattoNode J hJ s (s + h) j - s)))
    simp only [directFinePicard, directFineUpdate, directFineNodalIntegral, integratedLobatto]
    apply (measurable_fst.add (measurable_snd.const_smul (Real.exp (u - s) - 1))).add
    exact Finset.measurable_sum _ (fun j _ => (hnode j).const_smul
      ((basedPolynomialPrimitive s (Lagrange.basis Finset.univ (lobattoNode J hJ s (s + h)) j)).eval u))

theorem measurable_fineCache : Measurable (fun z : E => Oracle.normalizedField score s z) :=
  (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_id)

theorem measurable_finePicard_cached (K : ℕ) (u : ℝ) :
    Measurable (fun z : E => directFinePicard hJ s h z (Oracle.normalizedField score s z)
      (Oracle.normalizedField score) K u) :=
  (measurable_finePicard hJ s h score hscore K u).comp
    (measurable_id.prodMk (measurable_fineCache s score hscore))

theorem measurable_fineSamples_cached (K : ℕ) (j : Fin J) :
    Measurable (fun z : E => directFineSamples hJ s h (Oracle.normalizedField score s z)
      (Oracle.normalizedField score)
      (directFinePicard hJ s h z (Oracle.normalizedField score s z) (Oracle.normalizedField score) K) j) := by
  exact ((Oracle.measurable_normalizedField hscore).comp
    (measurable_const.prodMk (measurable_finePicard_cached hJ s h score hscore K _))).sub
      ((measurable_fineCache s score hscore).const_smul
        (Real.exp (lobattoNode J hJ s (s + h) j - s)))

omit hscore in
theorem fineStoredRecurrence_succ_cached (z : E) (K : ℕ) :
    fineStoredRecurrence hJ s h z (Oracle.normalizedField score s z) score (K + 1) =
      some (directFineSamples hJ s h (Oracle.normalizedField score s z) (Oracle.normalizedField score)
        (directFinePicard hJ s h z (Oracle.normalizedField score s z) (Oracle.normalizedField score) K)) := by
  rw [fineStoredRecurrence, fineRound_full_samples hJ s h z _ score _ rfl,
    fineStoredRecurrence_eq_picard hJ s h z _ score K rfl]

theorem measurable_fineStored_cached (K : ℕ) :
    Measurable (fun z : E => fineStoredRecurrence hJ s h z (Oracle.normalizedField score s z) score K) := by
  cases K with
  | zero => exact measurable_const
  | succ K =>
    simp only [fineStoredRecurrence_succ_cached]
    exact measurable_someFine (Measurable.of_eval (measurable_fineSamples_cached hJ s h score hscore K))

theorem measurable_finePredictor_result (K : ℕ) :
    Measurable (fun z : E => (run score (finePredictorProgram hJ s h z K)).1) := by
  simp only [run_finePredictor_value]
  exact (measurable_fineCache s score hscore).prodMk
    (measurable_fineStored_cached hJ s h score hscore K)

theorem measurable_finePicardEvent (K : ℕ) (j : Fin (J - 1)) :
    Measurable (fun z : E =>
      let q := finePicardQuery hJ s h z (Oracle.normalizedField score s z) score K j
      (q, score q.variance q.physicalPoint)) := by
  have hp := measurable_finePicard_cached hJ s h score hscore K (fineNode hJ s h j)
  have hq : Measurable (fun z : E => finePicardQuery hJ s h z
      (Oracle.normalizedField score s z) score K j) := measurable_scoreQuery measurable_const hp
  have ht : Measurable (fun _ : E => Oracle.noiseVariance (fineNode hJ s h j)) := measurable_const
  exact hq.prodMk (hscore.comp (ht.prodMk (hp.const_smul (Oracle.noiseScale (fineNode hJ s h j)))))

theorem measurable_finePredictor_trace (K : ℕ) :
    Measurable (fun z : E => (run score (finePredictorProgram hJ s h z K)).2) := by
  simp only [run_finePredictor_trace]
  apply measurable_scoreTrace_head_rows (show 0 < J - 1 by omega)
  · exact (measurable_scoreQuery measurable_const measurable_id).prodMk
      (hscore.comp (measurable_const.prodMk (measurable_id.const_smul (Oracle.noiseScale s))))
  · intro k j
    exact measurable_finePicardEvent hJ s h score hscore k j

/-- Stored finite values and the full chronological event list are jointly measurable. -/
theorem measurable_finePredictor_run (K : ℕ) :
    Measurable (fun z : E => run score (finePredictorProgram hJ s h z K)) :=
  (measurable_finePredictor_result hJ s h score hscore K).prodMk
    (measurable_finePredictor_trace hJ s h score hscore K)

end SqrtDiffusion.Algorithm.Execution
