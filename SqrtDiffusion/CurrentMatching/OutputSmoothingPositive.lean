import SqrtDiffusion.CurrentMatching.OutputSmoothing
import DiffusionLower.CurrentManuscript.Classes

/-! Output smoothing on the same all-positive-time input class: no oracle
replacement or extra evaluation is introduced by the unit-noise reduction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.OutputSmoothing
open SqrtDiffusion
attribute [local instance] isProbabilityMeasure_smoothed
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem smoothAlgorithm_countOn (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (S : Set (Input d D δ esc)) :
    positiveCountOn (smoothAlgorithm A δ) (μ.prod (stdGaussian (Euc d))) S = positiveCountOn A μ S := by
  unfold positiveCountOn
  congr 1
  funext I
  exact smoothAlgorithm_count A μ δ I.val.positiveOracle I.val.measurable_positiveOracle

theorem smoothAlgorithm_terminatesOn (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (S : Set (Input d D δ esc)) :
    positiveTerminatesOn (smoothAlgorithm A δ) (μ.prod (stdGaussian (Euc d))) S ↔ positiveTerminatesOn A μ S := by
  unfold positiveTerminatesOn
  apply forall_congr'
  intro I
  rw [← mem_ae_iff,← mem_ae_iff]
  exact smoothAlgorithm_terminates_iff A μ δ I.val.positiveOracle I.val.measurable_positiveOracle

theorem smoothAlgorithm_positiveOutput (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (I : Input d D δ esc) :
    positiveOutput (smoothAlgorithm A δ) (μ.prod (stdGaussian (Euc d))) I =
      noiseKernel d δ ∘ₘ positiveOutput A μ I :=
  smoothAlgorithm_output A μ δ I.positiveOracle I.measurable_positiveOracle

/-- The literal output-smoothing reduction to unit noise in line 3887,
with unchanged positive-time oracle and the exact original query count. -/
theorem smoothAlgorithm_tv (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (I : Input d D δ esc) :
    totalVariationDistance (smoothed I.prior 1)
      (positiveOutput (smoothAlgorithm A δ) (μ.prod (stdGaussian (Euc d))) I) ≤
        totalVariationDistance I.target (positiveOutput A μ I) := by
  simpa only [smoothAlgorithm_positiveOutput,Input.target] using
    smoothing_tv I.prior (positiveOutput A μ I) hδ hδ1

theorem smoothAlgorithm_squaredHellinger (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (I : Input d D δ esc) :
    squaredHellinger (smoothed I.prior 1)
      (positiveOutput (smoothAlgorithm A δ) (μ.prod (stdGaussian (Euc d))) I) ≤
        squaredHellinger I.target (positiveOutput A μ I) := by
  simpa only [smoothAlgorithm_positiveOutput,Input.target] using
    smoothing_squaredHellinger I.prior (positiveOutput A μ I) hδ hδ1

theorem smoothAlgorithm_hellinger (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (I : Input d D δ esc) :
    Real.sqrt (squaredHellinger (smoothed I.prior 1)
      (positiveOutput (smoothAlgorithm A δ) (μ.prod (stdGaussian (Euc d))) I)) ≤
        Real.sqrt (squaredHellinger I.target (positiveOutput A μ I)) :=
  Real.sqrt_le_sqrt (smoothAlgorithm_squaredHellinger A μ hδ hδ1 I)

end DiffusionLower.CurrentManuscript.OutputSmoothing
