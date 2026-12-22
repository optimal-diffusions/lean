import SqrtDiffusion.CurrentUpper.SourceNumericalGate
import SqrtDiffusion.Posterior.EulerDensity

/-! Trace consequence of the genuine nonnegative source moment certificate. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory SqrtDiffusion.Posterior
open scoped ENNReal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The same genuine nonnegative certificate bounds the actual covariance
trace, at the intrinsic dimension scale. -/
theorem sourceRadialBudget_trace_le (prior : Measure E) [IsProbabilityMeasure prior]
    {c K u : ℝ} (hc : 0<c) (x : E)
    (hbudget : sourceRadialBudget prior c u x≤ENNReal.ofReal (Real.exp K)) :
    Matrix.trace (channelCovarianceMatrix prior u x)≤K/c := by
  classical
  have he := sourceRadialBudget_spec prior c u x K hbudget
  have ht := trace_channelCovMat prior u x
  change Matrix.trace (channelCovarianceMatrix prior u x)=
    SqrtDiffusion.Channel.operatorTrace (SqrtDiffusion.Channel.posteriorCovariance prior u x) at ht
  rw [ht,← SqrtDiffusion.Channel.integral_posteriorFluctuation_norm_sq]
  exact integral_norm_sq_le_of_exponential c K hc (SqrtDiffusion.Channel.posteriorFluctuation prior u x)
    ((SqrtDiffusion.Channel.memLp_posteriorFluctuation prior u x 2).integrable_norm_pow') he.1 he.2

end SqrtDiffusion.CurrentUpper
