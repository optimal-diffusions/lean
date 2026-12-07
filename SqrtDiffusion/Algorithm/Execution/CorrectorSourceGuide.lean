import SqrtDiffusion.Algorithm.Execution.CorrectorSchedule

/-! # Unlagged guides from the actually returned fine/coarse arrays

The starting cache is the one already returned by the physical predictor. The
coarse identity applies only when that real pre-corrector was prepared.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor Set
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ) (z : EuclideanSpace ℝ ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

def fineCorrectorInput (out : E × FineStored J ι) : E × CorrectorStored J ι := (out.1, .inl out.2)
def coarseCorrectorInput (out : CoarsePreparedResult J ι) : E × CorrectorStored J ι :=
  (out.1.cache, .inr out.2.2.2.1)

theorem run_finePredictor_guide (u : ℝ) :
    let out := fineCorrectorInput (run score (finePredictorProgram hJ s h z J)).1
    correctorGuide hJ s h eta z out.1 out.2 u =
      directFineFieldPredictor hJ s h z (Oracle.normalizedField score) u -
        (1 - Real.exp (-eta * (u - s))) • (z - Oracle.normalizedField score s z) := by
  dsimp only [fineCorrectorInput, correctorGuide, correctorStoredEval, Sum.elim_inl]
  rw [run_finePredictor_source, run_finePredictor_cache]

variable (Cstar delta L ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι)
variable (gs : Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

theorem run_coarsePrecorrector_cache :
    (run score (coarsePrecorrectorProgram hJ s h Cstar z delta L ell g0 g1 gs)).1.1.cache =
      Oracle.normalizedField score s z := by
  rw [run_coarsePrecorrector_prefix, run_coarsePrefix_cache]

theorem run_coarsePrecorrector_guide (u : ℝ)
    (hp : (run score (coarsePrecorrectorProgram hJ s h Cstar z delta L ell g0 g1 gs)).1.2.2.1 = true) :
    let out := coarseCorrectorInput (run score (coarsePrecorrectorProgram hJ s h Cstar z delta L ell g0 g1 gs)).1
    correctorGuide hJ s h eta z out.1 out.2 u =
      directCoarseFieldPredictor hJ s h z (Oracle.normalizedField score) u -
        (1 - Real.exp (-eta * (u - s))) • (z - Oracle.normalizedField score s z) := by
  dsimp only [coarseCorrectorInput, correctorGuide, correctorStoredEval, Sum.elim_inr]
  rw [run_coarsePrecorrector_source hJ s h Cstar z delta L score ell g0 g1 gs u hp,
    run_coarsePrecorrector_cache]

end SqrtDiffusion.Algorithm.Execution
