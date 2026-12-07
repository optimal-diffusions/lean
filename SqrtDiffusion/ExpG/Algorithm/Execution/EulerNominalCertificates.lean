import SqrtDiffusion.Algorithm.Execution.EulerNominalCertificates

/-! # The trace bound from the exponential moment bound at a generic exponent

`Algorithm.Execution.posteriorTrace_le_of_nominalMoment` is the case `θ = 1/32` (trace `≤ 32 D`).  Here the
exponent is a parameter: `E exp(θ Θ) ≤ e^D` gives `E Θ ≤ D/θ`, and `|Y - m|² ≤ Θ`. -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {θ : ℝ}
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem posteriorTrace_le_of_nominalMoment (hθ : 0 < θ) {s D : ℝ} {z : EuclideanSpace ℝ ι}
    (h : Posterior.PosteriorExpMoment prior s z θ D) :
    Matrix.trace (Posterior.channelCovMat prior s z) ≤ D / θ := by
  classical
  have e : ∀ y, Channel.posteriorTheta prior s z y / (1 / θ) = θ * Channel.posteriorTheta prior s z y := by
    intro y; field_simp
  have he : Integrable (fun y => Real.exp (Channel.posteriorTheta prior s z y / (1 / θ)))
      (Channel.posterior prior s z) := by
    have h1 : Integrable (fun y => Real.exp (θ * Channel.posteriorTheta prior s z y))
        (Channel.posterior prior s z) := h.1
    simpa only [e] using h1
  have hb : (∫ y, Real.exp (Channel.posteriorTheta prior s z y / (1 / θ))
      ∂Channel.posterior prior s z) ≤ Real.exp D := by
    have h2 : (∫ y, Real.exp (θ * Channel.posteriorTheta prior s z y)
        ∂Channel.posterior prior s z) ≤ Real.exp D := h.2
    simpa only [e] using h2
  have ht : Measurable (Channel.posteriorTheta prior s z) := by
    simpa only [Function.comp_def] using (Channel.measurable_posteriorTheta_fixed prior s).comp
      (measurable_const.prodMk measurable_id : Measurable (fun y : EuclideanSpace ℝ ι => (z,y)))
  have hc : (0 : ℝ) < 1 / θ := by positivity
  have hi := Channel.integrable_of_integrable_exp_div (Channel.posterior prior s z)
    (Channel.posteriorTheta prior s z) ht (Channel.posteriorTheta_nonneg prior s z) hc he
  have hm := Channel.integral_le_of_exp_integral_le (Channel.posterior prior s z)
    (Channel.posteriorTheta prior s z) ht (Channel.posteriorTheta_nonneg prior s z) hc he hb
  have hn := (Channel.memLp_posteriorFluctuation prior s z 2).integrable_norm_pow'
  have hle := integral_mono hn hi (fun y => show
    ‖Channel.posteriorFluctuation prior s z y‖ ^ 2 ≤ Channel.posteriorTheta prior s z y from
    le_add_of_nonneg_right (abs_nonneg _))
  rw [Channel.integral_posteriorFluctuation_norm_sq] at hle
  rw [Posterior.trace_channelCovMat]
  have : 1 / θ * D = D / θ := by ring
  linarith

end SqrtDiffusion.RhoJ.ExpG
