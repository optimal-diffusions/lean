import SqrtDiffusion.Channel.IntegratedDerivative
import SqrtDiffusion.Channel.TraceDriftIntegrability
import SqrtDiffusion.Channel.EnergyContinuity
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma integral_trace_increment (μ : Measure E) [IsProbabilityMeasure μ]
    (a b : ℝ) :
    (∫ z, operatorTrace (posteriorCovariance μ b z) ∂outputLaw μ b) -
    (∫ z, operatorTrace (posteriorCovariance μ a z) ∂outputLaw μ a) =
      ∫ t in a..b, (2*(∫ z, operatorTrace (posteriorCovariance μ t z) ∂outputLaw μ t) -
        2*(∫ z, covarianceEnergy μ t z ∂outputLaw μ t)) := by
  have hm : Measurable (Function.uncurry (fun t (p : E × E) => posteriorTraceDrift μ t (Real.exp t • p.1+p.2) p.1)) := by
    change Measurable (fun p : ℝ × (E × E) => posteriorTraceDrift μ p.1 (Real.exp p.1 • p.2.1+p.2.2) p.2.1)
    have hmap : Measurable (fun p : ℝ × (E × E) => ((p.1,Real.exp p.1 • p.2.1+p.2.2),p.2.1)) := by fun_prop
    convert (measurable_posteriorTraceDrift μ).comp hmap using 1
    rfl
  have h := T2IntegratedDerivative.integral_sub_integral_eq_intervalIntegral_integral_of_uniform_integral_abs_le
    (μ := μ.prod (stdGaussian E)) (a := a) (b := b)
    (f := fun t (p : E × E) => ‖posteriorNoiseField μ t p.1 p.2‖^2)
    (fprime := fun t (p : E × E) => posteriorTraceDrift μ t (Real.exp t • p.1+p.2) p.1)
    (integrable_noiseField_norm_pow μ a 2) (integrable_noiseField_norm_pow μ b 2)
    (fun p t _ => hasDerivAt_noise_norm_sq_traceDrift μ t p.1 p.2)
    hm (fun t _ => integrable_signal_noise_traceDrift μ t)
    (fun t _ => integral_signal_noise_abs_traceDrift_le μ t)
  simpa only [integral_noise_norm_sq_eq_trace, integral_signal_noise_traceDrift] using h
lemma hasDerivAt_integral_trace_posteriorCovariance (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    HasDerivAt (fun t => ∫ z, operatorTrace (posteriorCovariance μ t z) ∂outputLaw μ t)
      (2*(∫ z, operatorTrace (posteriorCovariance μ u z) ∂outputLaw μ u) -
        2*(∫ z, covarianceEnergy μ u z ∂outputLaw μ u)) u := by
  let F : ℝ → ℝ := fun t => 2*(∫ z, operatorTrace (posteriorCovariance μ t z) ∂outputLaw μ t) -
    2*(∫ z, covarianceEnergy μ t z ∂outputLaw μ t)
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t =>
    ((continuousAt_integral_trace_posteriorCovariance μ t).const_mul 2).sub
      ((continuousAt_integral_covarianceEnergy μ hμ t).const_mul 2))
  have hd := (intervalIntegral.integral_hasDerivAt_right (a := u) (b := u)
    (hF.intervalIntegrable u u) hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_add
    (∫ z, operatorTrace (posteriorCovariance μ u z) ∂outputLaw μ u)
  convert hd using 1
  funext t
  have he := integral_trace_increment μ u t
  change _ - _ = ∫ s in u..t, F s at he
  linarith
end SqrtDiffusion.Channel
