import SqrtDiffusion.Posterior.HullInterpolation
import SqrtDiffusion.Posterior.PairJeffreys

/-! # Actual covariance traces controlled by a common-centre statistic

All square integrability is supplied by the Gaussian posterior kernel. No prior
second moment or ambient-dimensional Frobenius-to-trace estimate is assumed.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual common-centre statistic is integrable under every endpoint posterior. -/
theorem integrable_channelStatistic_posterior (s t : ℝ) (z w : EuclideanSpace ℝ ι) :
    Integrable (channelExpMomentStatistic prior s z) (Channel.posterior prior t w) := by
  have hU := memLp_posteriorFluctuation_posterior (prior := prior) s z t w
  have hi := hU.integrable (by norm_num)
  exact hU.integrable_norm_pow'.add (hi.const_inner _).abs

/-- Actual variance minimization retains the physical exp(t−s)² normalization. -/
theorem posteriorCovariance_trace_nonneg_le_statistic (s t : ℝ) (z w : EuclideanSpace ℝ ι) :
    0≤Channel.operatorTrace (Channel.posteriorCovariance prior t w) ∧
    Channel.operatorTrace (Channel.posteriorCovariance prior t w) ≤
      Real.exp (t-s)^2*(∫ y, channelExpMomentStatistic prior s z y ∂Channel.posterior prior t w) := by
  constructor
  · rw [← Channel.integral_posteriorFluctuation_norm_sq]
    exact integral_nonneg (fun _ => sq_nonneg _)
  · have hi := memLp_posteriorFluctuation_posterior (prior := prior) s z t w
    have hstat : (∫ y, ‖Channel.posteriorFluctuation prior s z y‖^2 ∂Channel.posterior prior t w) ≤
        ∫ y, channelExpMomentStatistic prior s z y ∂Channel.posterior prior t w := by
      apply integral_mono hi.integrable_norm_pow' (integrable_channelStatistic_posterior prior s t z w)
      intro y
      exact le_add_of_nonneg_right (abs_nonneg _)
    have hv := integral_norm_sq_signal_sub prior s t w (Channel.posteriorMean prior s z)
    have hv' : Real.exp (s-t)^2*Channel.operatorTrace (Channel.posteriorCovariance prior t w) ≤
        ∫ y, channelExpMomentStatistic prior s z y ∂Channel.posterior prior t w := by
      change (∫ y, ‖Channel.posteriorFluctuation prior s z y‖^2 ∂Channel.posterior prior t w)=_ at hv
      linarith [sq_nonneg ‖Real.exp (s-t) • Channel.posteriorMean prior t w-Channel.posteriorMean prior s z‖]
    have he : Real.exp (t-s)^2*Real.exp (s-t)^2=1 := by
      rw [← mul_pow,← Real.exp_add]
      simp
    calc
      _ = Real.exp (t-s)^2*(Real.exp (s-t)^2*Channel.operatorTrace (Channel.posteriorCovariance prior t w)) := by
        rw [← mul_assoc,he,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hv' (sq_nonneg _)

end SqrtDiffusion.Posterior
