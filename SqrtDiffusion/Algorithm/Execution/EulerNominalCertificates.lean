import SqrtDiffusion.Algorithm.Execution.ExactNominalMoment
import SqrtDiffusion.Channel.ExponentialMeanBound
import SqrtDiffusion.Oracle.NominalLawDomination
import SqrtDiffusion.Algorithm.Execution.CoarseJointCount

/-! # Earlier genuine certificates bound the Euler density distortion

The moment certificate is the existing integrability-bearing predicate at 1/32.
The baseline covariance threshold is the actual source factor three. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem posteriorTrace_le_of_nominalMoment {s D : ℝ} {z : EuclideanSpace ℝ ι}
    (h : Posterior.PosteriorExpMoment prior s z (1 / 32) D) :
    Matrix.trace (Posterior.channelCovMat prior s z) ≤ 32 * D := by
  classical
  have he : Integrable (fun y => Real.exp (Channel.posteriorTheta prior s z y / 32))
      (Channel.posterior prior s z) := by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
      Channel.integrable_posterior_theta_exp prior s z
  have hb : (∫ y, Real.exp (Channel.posteriorTheta prior s z y / 32)
      ∂Channel.posterior prior s z) ≤ Real.exp D := by
    have hm := (posteriorExpMoment_iff_conditional_le prior s z D).mp h
    simpa only [Channel.posteriorThetaExponentialMoment, one_div, div_eq_mul_inv, one_mul, mul_comm] using hm
  have ht : Measurable (Channel.posteriorTheta prior s z) := by
    simpa only [Function.comp_def] using (Channel.measurable_posteriorTheta_fixed prior s).comp
      (measurable_const.prodMk measurable_id : Measurable (fun y : EuclideanSpace ℝ ι => (z,y)))
  have hi := Channel.integrable_of_integrable_exp_div (Channel.posterior prior s z)
    (Channel.posteriorTheta prior s z) ht (Channel.posteriorTheta_nonneg prior s z)
    (by norm_num : (0 : ℝ) < 32) he
  have hm := Channel.integral_le_of_exp_integral_le (Channel.posterior prior s z)
    (Channel.posteriorTheta prior s z) ht (Channel.posteriorTheta_nonneg prior s z)
    (by norm_num : (0 : ℝ) < 32) he hb
  have hn := (Channel.memLp_posteriorFluctuation prior s z 2).integrable_norm_pow'
  have hle := integral_mono hn hi (fun y => show
    ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 ≤ Channel.posteriorTheta prior s z y from
    le_add_of_nonneg_right (abs_nonneg _))
  rw [Channel.integral_posteriorFluctuation_norm_sq] at hle
  rw [Posterior.trace_channelCovMat]
  exact hle.trans hm

/-- The explicit deterministic support set for the projected retained history. -/
def eulerStartGood (s D L : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | Posterior.PosteriorExpMoment prior s z (1 / 32) D ∧
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat prior s z)) ≤ 3 * L}

theorem measurableSet_eulerStartGood (s D L : ℝ) : MeasurableSet (eulerStartGood prior s D L) := by
  have hF : Measurable (fun z : EuclideanSpace ℝ ι =>
      Posterior.frobeniusSq (Posterior.channelCovMat prior s z)) := by
    unfold Posterior.frobeniusSq Posterior.channelCovMat
    exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
      (Tests.measurable_historyChannelCovarianceEntry prior (fun _ => s) id
        measurable_const measurable_id i j).pow_const 2))
  have hM : MeasurableSet {z | Posterior.PosteriorExpMoment prior s z (1 / 32) D} := by
    simpa only [NominalMomentBad, Set.compl_ofPred, not_not] using
      (measurableSet_nominalMomentBad_fixed prior s D).compl
  exact hM.inter (measurableSet_le hF.sqrt measurable_const)

/-- The original analytic Euler density exponent with its earlier certificate bounds. -/
def eulerNominalBudget (h D L : ℝ) : ℝ :=
  (Real.exp (3 * h) - 1) ^ 2 / 2 * (32 * D + 9 * L ^ 2)

theorem eulerStartGood_frobeniusSq {s D L : ℝ} {z : EuclideanSpace ℝ ι}
    (hz : z ∈ eulerStartGood prior s D L) :
    Posterior.frobeniusSq (Posterior.channelCovMat prior s z) ≤ 9 * L ^ 2 := by
  have hf : 0 ≤ Posterior.frobeniusSq (Posterior.channelCovMat prior s z) := by
    unfold Posterior.frobeniusSq; positivity
  have hs := Real.sq_sqrt hf
  have hp := Real.sqrt_nonneg (Posterior.frobeniusSq (Posterior.channelCovMat prior s z))
  have hb := hz.2
  nlinarith

theorem eulerStartGood_distortion {s h D L : ℝ} {z : EuclideanSpace ℝ ι}
    (hz : z ∈ eulerStartGood prior s D L) :
    (Real.exp (3 * h) - 1) ^ 2 / 2 *
      (Matrix.trace (Posterior.channelCovMat prior s z) +
        Posterior.frobeniusSq (Posterior.channelCovMat prior s z)) ≤ eulerNominalBudget h D L :=
  mul_le_mul_of_nonneg_left
    (add_le_add (posteriorTrace_le_of_nominalMoment prior hz.1) (eulerStartGood_frobeniusSq prior hz))
    (by positivity)

end SqrtDiffusion.Algorithm.Execution
