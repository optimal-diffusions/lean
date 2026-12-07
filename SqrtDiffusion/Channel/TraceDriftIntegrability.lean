import SqrtDiffusion.Channel.TraceDrift
import SqrtDiffusion.Channel.UniformChannelMoments
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma measurable_posteriorTraceDrift (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : (ℝ × E) × E => posteriorTraceDrift μ p.1.1 p.1.2 p.2) := by
  have hU := measurable_posteriorFluctuation μ
  have hC : Measurable (fun p : (ℝ × E) × E => posteriorCovariance μ p.1.1 p.1.2) := (measurable_posteriorCovariance μ).comp measurable_fst
  have hm : Measurable (fun p : (ℝ × E) × E => posteriorMean μ p.1.1 p.1.2) := (measurable_posteriorMean μ).comp measurable_fst
  have hT : Measurable (fun p : (ℝ × E) × E => posteriorThirdVector μ p.1.1 p.1.2) := (measurable_posteriorThirdVector μ).comp measurable_fst
  have hc : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := by fun_prop
  unfold posteriorTraceDrift
  exact measurable_const.mul (hU.inner (hU.sub (hc.measurable.comp (hC.prodMk ((measurable_fst.snd.sub hm).add hU))) |>.add hT))
lemma integrable_joint_posteriorTraceDrift (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (fun p : E × E => posteriorTraceDrift μ u p.1 p.2) (jointLaw μ u) := by
  have hU2 := integrable_joint_fluctuation_moment μ u 2
  have hU4 := integrable_joint_fluctuation_moment μ u 4
  have hC (n : ℕ) := integrable_joint_output_function μ u
    (((measurable_posteriorCovariance μ).comp ((measurable_const (a := u)).prodMk measurable_id)).norm.pow_const n).stronglyMeasurable
    (integrable_posteriorCovariance_norm_pow μ u n)
  have hr := integrable_joint_output_function μ u
    ((measurable_id.sub ((measurable_posteriorMean μ).comp ((measurable_const (a := u)).prodMk measurable_id))).norm.pow_const 2).stronglyMeasurable
    (integrable_meanResidual_norm_pow μ u 2)
  have hT := integrable_joint_output_function μ u
    (((measurable_posteriorThirdVector μ).comp ((measurable_const (a := u)).prodMk measurable_id)).norm.pow_const 2).stronglyMeasurable
    (integrable_posteriorThirdVector_norm_pow μ u 2)
  apply (((((hU2.const_mul 3).add (hU4.const_mul 2)).add (hC 4)).add (hC 2)).add hr |>.add hT).mono'
    (((measurable_posteriorTraceDrift μ).comp (((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable)
  filter_upwards [] with p
  exact traceDrift_abs_bound _ _ _ _
lemma integrable_signal_noise_traceDrift (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (fun p : E × E => posteriorTraceDrift μ u (Real.exp u • p.1+p.2) p.1)
      (μ.prod (stdGaussian E)) :=
  (integrable_signal_noise_iff μ u
    (((measurable_posteriorTraceDrift μ).comp (((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd)).stronglyMeasurable)).mp
    (integrable_joint_posteriorTraceDrift μ u)

lemma integral_signal_noise_traceDrift (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) :
    (∫ p : E × E, posteriorTraceDrift μ u (Real.exp u • p.1+p.2) p.1 ∂μ.prod (stdGaussian E)) =
      2 * (∫ z, operatorTrace (posteriorCovariance μ u z) ∂outputLaw μ u) -
      2 * (∫ z, covarianceEnergy μ u z ∂outputLaw μ u) := by
  rw [← integral_posterior μ u (f := fun p : E × E => posteriorTraceDrift μ u p.1 p.2)
    (((measurable_posteriorTraceDrift μ).comp (((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable)
    (integrable_joint_posteriorTraceDrift μ u)]
  simp_rw [integral_posteriorTraceDrift]
  rw [integral_sub ((integrable_trace_posteriorCovariance μ u).const_mul 2)
    ((integrable_covarianceEnergy μ u).const_mul 2), integral_const_mul, integral_const_mul]
lemma integral_abs_posteriorTraceDrift_le (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    (∫ x, |posteriorTraceDrift μ u z x| ∂posterior μ u z) ≤
      3*(∫ x, ‖posteriorFluctuation μ u z x‖^2 ∂posterior μ u z) +
      2*(∫ x, ‖posteriorFluctuation μ u z x‖^4 ∂posterior μ u z) +
      ‖posteriorCovariance μ u z‖^4+‖posteriorCovariance μ u z‖^2+
      ‖z-posteriorMean μ u z‖^2+‖posteriorThirdVector μ u z‖^2 := by
  have h2 := (memLp_posteriorFluctuation μ u z 2).integrable_norm_pow'
  have h4 := (memLp_posteriorFluctuation μ u z 4).integrable_norm_pow'
  have h1 : Integrable (fun x => 3*‖posteriorFluctuation μ u z x‖^2+2*‖posteriorFluctuation μ u z x‖^4) (posterior μ u z) :=
    (h2.const_mul 3).add (h4.const_mul 2)
  have h2' := h1.add (integrable_const (‖posteriorCovariance μ u z‖^4))
  have h3 := h2'.add (integrable_const (‖posteriorCovariance μ u z‖^2))
  have h4' := h3.add (integrable_const (‖z-posteriorMean μ u z‖^2))
  have h5 := h4'.add (integrable_const (‖posteriorThirdVector μ u z‖^2))
  simp only [Pi.add_def] at h2' h3 h4' h5
  calc
    _ ≤ ∫ x, 3*‖posteriorFluctuation μ u z x‖^2+2*‖posteriorFluctuation μ u z x‖^4+
        ‖posteriorCovariance μ u z‖^4+‖posteriorCovariance μ u z‖^2+
        ‖z-posteriorMean μ u z‖^2+‖posteriorThirdVector μ u z‖^2 ∂posterior μ u z := by
      exact integral_mono (integrable_posteriorTraceDrift μ u z).abs h5 (fun x => traceDrift_abs_bound _ _ _ _)
    _ = _ := by
      rw [integral_add h4' (integrable_const _), integral_add h3 (integrable_const _),
        integral_add h2' (integrable_const _), integral_add h1 (integrable_const _),
        integral_add (h2.const_mul 3) (h4.const_mul 2), integral_const_mul, integral_const_mul]
      simp
noncomputable def gaussianTraceDriftBound (ι : Type*) [Fintype ι] : ℝ :=
  3 * (2^3 * ∫ g : EuclideanSpace ℝ ι, ‖g‖^2 ∂stdGaussian (EuclideanSpace ℝ ι)) +
  3 * (2^5 * ∫ g : EuclideanSpace ℝ ι, ‖g‖^4 ∂stdGaussian (EuclideanSpace ℝ ι)) +
  (2^9 * ∫ g : EuclideanSpace ℝ ι, ‖g‖^8 ∂stdGaussian (EuclideanSpace ℝ ι)) +
  (2^7 * ∫ g : EuclideanSpace ℝ ι, ‖g‖^6 ∂stdGaussian (EuclideanSpace ℝ ι)) +
  ∫ g : EuclideanSpace ℝ ι, ‖g‖^2 ∂stdGaussian (EuclideanSpace ℝ ι)

lemma integral_signal_noise_abs_traceDrift_le (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) :
    (∫ p : E × E, |posteriorTraceDrift μ u (Real.exp u • p.1+p.2) p.1| ∂μ.prod (stdGaussian E)) ≤
      gaussianTraceDriftBound ι := by
  have hm : Measurable (fun p : E × E => |posteriorTraceDrift μ u p.1 p.2|) := by
    simpa only [Real.norm_eq_abs, Function.comp_def] using ((measurable_posteriorTraceDrift μ).comp
      (((measurable_const (a := u)).prodMk measurable_fst).prodMk measurable_snd)).norm
  have hi := (integrable_joint_posteriorTraceDrift μ u).abs
  have hp : Integrable (fun z => ∫ x, |posteriorTraceDrift μ u z x| ∂posterior μ u z) (outputLaw μ u) := by
    rw [← posterior_disintegration] at hi
    exact hi.integral_compProd
  rw [← integral_posterior μ u (f := fun p : E × E => |posteriorTraceDrift μ u p.1 p.2|) hm.aestronglyMeasurable hi]
  have h2 := integrable_posterior_fluctuation_moment μ u 2
  have h4 := integrable_posterior_fluctuation_moment μ u 4
  have hC4 := integrable_posteriorCovariance_norm_pow μ u 4
  have hC2 := integrable_posteriorCovariance_norm_pow μ u 2
  have hr := integrable_meanResidual_norm_pow μ u 2
  have hT := integrable_posteriorThirdVector_norm_pow μ u 2
  have h1 := (h2.const_mul 3).add (h4.const_mul 2)
  have ha := h1.add hC4
  have hb := ha.add hC2
  have hc := hb.add hr
  have hd := hc.add hT
  simp only [Pi.add_def] at h1 ha hb hc hd
  apply (integral_mono hp hd (fun z => integral_abs_posteriorTraceDrift_le μ u z)).trans
  change (∫ z, 3*(∫ x, ‖posteriorFluctuation μ u z x‖^2 ∂posterior μ u z) +
      2*(∫ x, ‖posteriorFluctuation μ u z x‖^4 ∂posterior μ u z) +
      ‖posteriorCovariance μ u z‖^4+‖posteriorCovariance μ u z‖^2+
      ‖z-posteriorMean μ u z‖^2+‖posteriorThirdVector μ u z‖^2 ∂outputLaw μ u) ≤ _
  rw [integral_add hc hT, integral_add hb hr, integral_add ha hC2, integral_add h1 hC4,
    integral_add (h2.const_mul 3) (h4.const_mul 2), integral_const_mul, integral_const_mul]
  have hu2 := integral_fluctuation_moment_le_gaussian μ u 2
  have hu4 := integral_fluctuation_moment_le_gaussian μ u 4
  have hc4 := integral_covariance_norm_pow_le_gaussian μ u 4
  have hc2 := integral_covariance_norm_pow_le_gaussian μ u 2
  have ht2 := integral_thirdVector_norm_pow_le_gaussian μ u 2
  have hr2 := integral_meanResidual_norm_pow_le_gaussian μ u 2
  unfold gaussianTraceDriftBound
  norm_num only at hu2 hu4 hc4 hc2 ht2 ⊢
  linarith
end SqrtDiffusion.Channel
