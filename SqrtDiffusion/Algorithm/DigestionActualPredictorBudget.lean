import SqrtDiffusion.Algorithm.DigestionMaskedRetainedPredictor
import SqrtDiffusion.Algorithm.DigestionMaskedActualTape
import SqrtDiffusion.Algorithm.DigestionNativeKernelLaw
import SqrtDiffusion.Algorithm.NovemberGridBadCountBudgets

/-! The nominal analytic predictor budget is exactly the predictor term
in the actual fixed-selector global bad-count ledger. The recorder keeps
the executed cache and infinite native Gaussian tape, not an auxiliary
query program. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

variable {d N J : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def ProgramConfig.predictorActualGood (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (cacheCut locCut : Site N → Level J → ℝ)
    (scoreCut : Site N → Level J → ℝ≥0∞) (s : Site N) (j : Level J) :
    Set (V × RetainedVisitData d) :=
  (c.predictorActualBad hm hr prior score (s,j) (cacheCut s j) (locCut s j) (scoreCut s j))ᶜ

theorem ProgramConfig.predictorActualGood_measurable (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (cacheCut locCut : Site N → Level J → ℝ) (scoreCut : Site N → Level J → ℝ≥0∞)
    (s : Site N) (j : Level J) :
    MeasurableSet (c.predictorActualGood hm hr prior score cacheCut locCut scoreCut s j) :=
  (c.predictorActualBad_measurable hm hr prior score hs (s,j) _ _ _).compl

/-- Pullback by the literal recorder, on a chosen nominal start law. This
is the exact nominal BPred term of the stochastic bad-count theorem. -/
theorem ProgramConfig.predictorBad_nativeRecorder_eq_finite (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (cacheCut locCut : Site N → Level J → ℝ) (scoreCut : Site N → Level J → ℝ≥0∞)
    (s : Site N) (j : Level J) (Q : Measure V) [IsFiniteMeasure Q] :
    (Q.prod (nativeNodalLaw d))
      (predictorBad (c.nativeRecorder score)
        (c.predictorActualGood hm hr prior score cacheCut locCut scoreCut) s j) =
    (Q.prod (predictorTapeLaw c.m c.Jp))
      (MaskedPredictorData.badRun (c.predictorData hm hr score (s,j)) prior
        (cacheCut s j) (locCut s j) (scoreCut s j) (fullHorizonPaidCount c.m c.Jp)) := by
  let U := c.predictorActualBad hm hr prior score (s,j) (cacheCut s j) (locCut s j) (scoreCut s j)
  let f := fun w : V × (ℕ → V) => (w.1,c.nativeRecorder score (((s,w.1),j),w.2))
  have hf₀ : Measurable (fun w : V × (ℕ → V) => (((s,w.1),j),w.2)) :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have hf : Measurable f := measurable_fst.prodMk ((c.nativeRecorder_measurable score hs).comp hf₀)
  have hU : MeasurableSet U := c.predictorActualBad_measurable hm hr prior score hs (s,j) _ _ _
  have hEq : predictorBad (c.nativeRecorder score)
      (c.predictorActualGood hm hr prior score cacheCut locCut scoreCut) s j = f ⁻¹' U := by
    ext w
    exact not_not
  rw [hEq,← Measure.map_apply hf hU]
  exact c.predictorActualBad_measure hm hr prior score hs (s,j) Q _ _ _

end SqrtDiffusion.Algorithm.Digestion
