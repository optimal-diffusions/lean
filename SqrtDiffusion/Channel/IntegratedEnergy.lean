import SqrtDiffusion.Channel.TraceEnergyDerivative
import SqrtDiffusion.Channel.AveragedEnergy
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def averagedCovarianceTrace (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : ℝ :=
  ∫ z, operatorTrace (posteriorCovariance μ u z) ∂outputLaw μ u
noncomputable def averagedCovarianceEnergy (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : ℝ :=
  ∫ z, covarianceEnergy μ u z ∂outputLaw μ u
noncomputable def averagedFisherInformation (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : ℝ :=
  ∫ z, posteriorFisherInformation μ u z ∂outputLaw μ u
lemma continuous_averagedCovarianceTrace (μ : Measure E) [IsProbabilityMeasure μ] :
    Continuous (averagedCovarianceTrace μ) :=
  continuous_iff_continuousAt.mpr (continuousAt_integral_trace_posteriorCovariance μ)
lemma continuous_averagedCovarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) : Continuous (averagedCovarianceEnergy μ) :=
  continuous_iff_continuousAt.mpr (continuousAt_integral_covarianceEnergy μ hμ)
lemma averagedFisherInformation_eq (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    averagedFisherInformation μ u = averagedCovarianceTrace μ u + averagedCovarianceEnergy μ u :=
  integral_posteriorFisherInformation_eq_energy μ hμ u
lemma integral_averagedCovarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (a b : ℝ) :
    (∫ u in a..b, averagedCovarianceEnergy μ u) =
      (∫ u in a..b, averagedCovarianceTrace μ u) +
      (averagedCovarianceTrace μ a - averagedCovarianceTrace μ b)/2 := by
  have h := integral_trace_increment μ a b
  change averagedCovarianceTrace μ b - averagedCovarianceTrace μ a =
    ∫ u in a..b, 2*averagedCovarianceTrace μ u - 2*averagedCovarianceEnergy μ u at h
  rw [intervalIntegral.integral_sub
    ((continuous_averagedCovarianceTrace μ).intervalIntegrable a b |>.const_mul 2)
    ((continuous_averagedCovarianceEnergy μ hμ).intervalIntegrable a b |>.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  linarith
lemma integral_averaged_totalEnergy (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (a b : ℝ) :
    (∫ u in a..b, averagedCovarianceEnergy μ u + averagedFisherInformation μ u) =
      3*(∫ u in a..b, averagedCovarianceTrace μ u) +
      averagedCovarianceTrace μ a - averagedCovarianceTrace μ b := by
  simp_rw [averagedFisherInformation_eq μ hμ]
  have h1 : IntervalIntegrable (averagedCovarianceTrace μ) volume a b := (continuous_averagedCovarianceTrace μ).intervalIntegrable a b
  have h2 : IntervalIntegrable (averagedCovarianceEnergy μ) volume a b := (continuous_averagedCovarianceEnergy μ hμ).intervalIntegrable a b
  rw [intervalIntegral.integral_add h2 (h1.add h2), intervalIntegral.integral_add h1 h2,
    integral_averagedCovarianceEnergy μ hμ a b]
  ring
lemma averagedCovarianceTrace_nonneg (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    0 ≤ averagedCovarianceTrace μ u := integral_nonneg (trace_posteriorCovariance_nonneg μ u)
lemma integral_averaged_totalEnergy_le_of_trace_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b D : ℝ} (hab : a ≤ b)
    (hD : ∀ u ∈ Set.Icc a b, averagedCovarianceTrace μ u ≤ D) :
    (∫ u in a..b, averagedCovarianceEnergy μ u + averagedFisherInformation μ u) ≤
      D * (3*(b-a)+1) := by
  rw [integral_averaged_totalEnergy μ hμ a b]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_averagedCovarianceTrace μ).intervalIntegrable a b)
    (intervalIntegrable_const (c := D)) hD
  rw [intervalIntegral.integral_const] at hi
  have ha := hD a ⟨le_rfl,hab⟩
  have hb := averagedCovarianceTrace_nonneg μ b
  simp only [smul_eq_mul] at hi
  nlinarith
lemma integral_averaged_totalEnergy_le_dimension (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b : ℝ} (hab : a ≤ b) :
    (∫ u in a..b, averagedCovarianceEnergy μ u + averagedFisherInformation μ u) ≤
      (Fintype.card ι : ℝ) * (3*(b-a)+1) := by
  exact integral_averaged_totalEnergy_le_of_trace_bound μ hμ hab
    (fun u _ => integral_trace_posteriorCovariance_le_dimension μ u)
end SqrtDiffusion.Channel
