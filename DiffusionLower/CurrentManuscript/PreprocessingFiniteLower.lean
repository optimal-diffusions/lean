import DiffusionLower.CurrentManuscript.PreprocessingOriginalBridge
import DiffusionLower.CurrentManuscript.PreprocessingCalibratedPhysical

/-! A finite current OriginalPrep/Fresh dense lower bound, with ordinary conditional error. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised
variable {m r N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem current_dense_original_finite_lower
    (useH : Bool) (A : OriginalPrep (r+m) N Ω S) (F : OriginalFresh (r+m) N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    {δ u esc : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (H : LabeledModerateFiniteBounds m r u (esc/8))
    (hm4 : 4≤m) (hr : 128≤r) (hD : 8*log 2≤κ*(m:ℝ))
    (hdecay : 128*(m:ℝ)^2*(2:ℝ)^(-3*(m:ℝ)/16)≤1)
    (hβ0 : (2:ℝ)^(-(cloudCount κ m:ℝ)/4)≤labeledModerateMass u)
    (hK : 1≤calibratedModerateK m u (esc/8))
    {P q : ℝ≥0∞} (hBudget : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (labeledAbsRate*(r+m:ℕ))))
    (hOff : ∀ I : Input (r+m) ((r+m:ℕ):ℝ) δ esc,
      I∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc labeledBothScoreC → IsSmoothField (r+m) (exactScore I.prior) →
      (∫⁻ p, A.queryCount I.positiveOracle p ∂originalTrainingLaw kind δ I.prior offline)≤P)
    (hOn : ∀ I : Input (r+m) ((r+m:ℕ):ℝ) δ esc,
      I∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc labeledBothScoreC → IsSmoothField (r+m) (exactScore I.prior) →
      (∫⁻ p, originalFreshCost A F I.positiveOracle p ∂(originalTrainingLaw kind δ I.prior offline).prod fresh)≤q)
    (hAcc : ∀ I : Input (r+m) ((r+m:ℕ):ℝ) δ esc,
      I∈allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc labeledBothScoreC → IsSmoothField (r+m) (exactScore I.prior) →
      (∫ p, ambientConditionalLoss useH A F fresh I p ∂originalTrainingLaw kind δ I.prior offline)≤
        (if useH then sqrt u else u)) :
    ENNReal.ofReal ((m:ℝ)*esc^2/(9437184*A₀*u))≤q := by
  have hh := current_labeled_calibrated_original_protocol_lower useH A F kind offline fresh hδ hδ' H hD hK
    (fun c hC => current_labeled_calibrated_physical_inputs H hm4 hr hD hdecay hβ0 hK hδ hδ' c hC)
    hBudget hOff hOn hAcc
  convert hh using 1
  congr 1
  ring

end DiffusionLower.CurrentManuscript
