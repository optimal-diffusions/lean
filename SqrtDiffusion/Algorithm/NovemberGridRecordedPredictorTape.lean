import SqrtDiffusion.Algorithm.NovemberGridActualPredictorTapeBudget
import SqrtDiffusion.Algorithm.NovemberGridExpectedBad

/-! The replayed row may record the finite tape instead of the derived
predictor values. With this representation the measurable good predicate
from the actual cache and nodal queries pulls back exactly through the
predictor map in the expected-count theorem. -/

open MeasureTheory Set
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Observable record of the same tape from which the executed guide is
computed; no additional nodal score calls are charged for reading it. -/
def recordPredictorTape {N J : ℕ} {V : Type*} :
    (State N E × Level J) × V → V := Prod.snd

omit [Fintype ι] in
theorem measurable_recordPredictorTape {N J : ℕ} {V : Type*} [MeasurableSpace V] :
    Measurable (recordPredictorTape (ι := ι) (N := N) (J := J) (V := V)) := measurable_snd

/-- Explicit prior-tape success predicate at each candidate; that candidate's
actual physical clock and step size enter all its Gaussian query points. -/
def gridPredictorTapeGood {N J : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (a b η c : ℝ) {m Jp r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (learned : ℝ × E → E)
    (cacheCut locCut : Site N → Level J → ℝ) (scoreCut : Site N → Level J → ℝ≥0∞)
    (s : Site N) (j : Level J) : Set (E × (Fin (fullHorizonPaidCount m Jp) → E)) :=
  ((learnedTapeData (J := Jp) (uniformClock a b s) (step ((b-a)/(N:ℝ)) j.val) η c hm hr learned).badRun
    prior (cacheCut s j) (locCut s j) (scoreCut s j) (fullHorizonPaidCount m Jp))ᶜ

theorem measurableSet_gridPredictorTapeGood {N J : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (a b η c : ℝ) {m Jp r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (learned : ℝ × E → E) (hLearned : Measurable learned)
    (cacheCut locCut : Site N → Level J → ℝ) (scoreCut : Site N → Level J → ℝ≥0∞)
    (s : Site N) (j : Level J) :
    MeasurableSet (gridPredictorTapeGood (Jp := Jp) prior a b η c hm hr learned cacheCut locCut scoreCut s j) :=
  (measurableSet_learnedTapeBad prior learned hLearned hm hr _ _ _).compl

/-- The sole remaining predictor probability argument of
`analyticPanel_exactLaw_badCount_le_actual_source_picard_predictor` is now
exactly `learnedTapeBad_measure_le_actual_MSE`, not a detached per-record
success probability. -/
theorem predictorBad_recordPredictorTape_eq {N J : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (a b η c : ℝ) {m Jp r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (learned : ℝ × E → E)
    (cacheCut locCut : Site N → Level J → ℝ) (scoreCut : Site N → Level J → ℝ≥0∞)
    (s : Site N) (j : Level J) :
    predictorBad recordPredictorTape
      (gridPredictorTapeGood (Jp := Jp) prior a b η c hm hr learned cacheCut locCut scoreCut) s j =
      (learnedTapeData (J := Jp) (uniformClock a b s) (step ((b-a)/(N:ℝ)) j.val) η c hm hr learned).badRun
        prior (cacheCut s j) (locCut s j) (scoreCut s j) (fullHorizonPaidCount m Jp) := by
  classical
  ext x
  exact not_not

end SqrtDiffusion.NovemberGridPadding.SinglePath
